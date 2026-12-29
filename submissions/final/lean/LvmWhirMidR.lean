import LvmWhirStart
import LvmWhirFolds
import LvmWhirSpec
import LvmWhirProgJ
import LvmWhirLevelFinal
import LvmWhirMidJ

-- LvmWhirPathR.lean
section
-- New for lvm2 (WP JB-L, J2): the WHIR doom relativised to the candidates that are not good (JB-L report §4,
-- "the relativised doom"). No upstream template: leanVM's extractor enumerates the list instead.
/-
  LeanVM.Protocol.Whir.Sound (lvm2: the relativised doom, definitions)
-/

namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd Finset
section
noncomputable def rootMsg {μ:ℕ} (q:Column μ) :
    (Fin laneBits→Bool)→(Fin (μ - laneBits)→Bool)→E :=
  fun u x ↦ blockOf q (bitsEquiv laneBits u) x
noncomputable def qMle {μ:ℕ} (q:Column μ) (pt:List E):E :=
  claimSum (eqEval pt) (rootMsg q)
def PathAt {μ m κ:ℕ} (q:Column μ) (fs:List E) (g:(Fin m→Bool)→(Fin κ→Bool)→E) :
    Prop :=
  ∀ u x,g u x=qMle q (fs ++ bitsL u ++ bitsL x)
def Tracked {μ m κ:ℕ} (Gd:Set (Column μ)) (fs:List E)
    (g:(Fin m→Bool)→(Fin κ→Bool)→E):Prop :=
  ∀ q∈Gd,¬ PathAt q fs g
def ViolR (P:LevelCode) {μ m:ℕ} (Gd:Set (Column μ)) (fs:List E)
    (O:(Fin m→Bool)→Fin P.n→E) (Φ:List E→E) (σ:E):Prop :=
  ∀ V∈iList P.code P.thr O,Tracked Gd fs (decode P V)→claimSum Φ (decode P V)≠σ
private theorem eqEval_cons' (x z:E) (a b:List E) :
    eqEval (x :: a) (z :: b)=(1 + x + z) * eqEval a b:=by
  simp only [eqEval,List.zipWith_cons_cons,foldl_mul_eq,List.prod_cons,one_mul]
private theorem eqEval_nil_right' (a:List E):eqEval a []=1:=by
  cases a <;> simp [eqEval]
private theorem eqEval_affine (a b r:List E) (c:E) :
    eqEval (a ++ c :: b) r=(1 - c) * eqEval (a ++ 0 :: b) r + c * eqEval (a ++ 1 :: b) r:=by
  induction a generalizing r with
  | nil =>
    cases r with
    | nil => simp only [eqEval_nil_right']; ring
    | cons z r => simp only [List.nil_append,eqEval_cons']; ring
  | cons x a ih =>
    cases r with
    | nil => simp only [eqEval_nil_right']; ring
    | cons z r => simp only [List.cons_append,eqEval_cons',ih r]; ring
private theorem eqEval_append' : ∀ (a₁ a₂ b₁ b₂:List E),a₁.length=b₁.length →
    eqEval (a₁ ++ a₂) (b₁ ++ b₂)=eqEval a₁ b₁ * eqEval a₂ b₂
  | [],_,[],_,_ => by simp [eqEval]
  | [],_,_ :: _,_,h => by simp at h
  | _ :: _,_,[],_,h => by simp at h
  | x :: a₁,a₂,z :: b₁,b₂,h => by
    simp only [List.cons_append,eqEval_cons',eqEval_append' a₁ a₂ b₁ b₂ (by simpa using h)]
    ring
private theorem eqEval_bitsL_bitsL {n:ℕ} (p p':Fin n→Bool) :
    eqEval (bitsL p') (bitsL p)=if p=p' then 1 else 0:=by
  classical
  rw [eqEval_bitsL (bitsL p') (length_bitsL p') p]
  have hb : ∀ b:Fin n,(if p b then (bitsL p').getD b 0 else 1 - (bitsL p').getD b 0) =
      if p b=p' b then 1 else 0:=by
    intro b
    have hg:(bitsL p').getD b 0=bitE (p' b):=by simp [bitsL,List.getD_eq_getElem?_getD]
    rw [hg]
    cases p b <;> cases p' b <;> simp [bitE]
  rw [Finset.prod_congr rfl fun b _ ↦ hb b,Finset.prod_boole]
  simp only [Finset.mem_univ,true_implies,funext_iff]
theorem qMle_affine {μ:ℕ} (q:Column μ) (a b:List E) (c:E) :
    qMle q (a ++ c :: b)=(1 - c) * qMle q (a ++ 0 :: b) + c * qMle q (a ++ 1 :: b):=by
  simp only [qMle,claimSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqEval_affine]
  ring
theorem qMle_bitsL {μ:ℕ} (q:Column μ) (u:Fin laneBits→Bool)
    (x:Fin (μ - laneBits)→Bool):qMle q (bitsL u ++ bitsL x)=rootMsg q u x:=by
  classical
  have hk : ∀ u' x',eqEval (bitsL u ++ bitsL x) (bitsL u' ++ bitsL x') * rootMsg q u' x' =
      if u'=u then (if x'=x then rootMsg q u x else 0) else 0:=by
    intro u' x'
    rw [eqEval_append' _ _ _ _ (by simp),eqEval_bitsL_bitsL,eqEval_bitsL_bitsL]
    split_ifs <;> simp_all
  simp only [qMle,claimSum,hk]
  simp
theorem pathAt_fold {μ m κ:ℕ} {q:Column μ} {fs:List E}
    {g:(Fin (m + 1)→Bool)→(Fin κ→Bool)→E} (h:PathAt q fs g) (c:E) :
    PathAt q (fs ++ [c]) (foldRows c g):=by
  intro u x
  rw [foldRows,h,h,bitsL_cons,bitsL_cons,bitE_false,bitE_true]
  have:=qMle_affine q fs (bitsL u ++ bitsL x) c
  simp only [List.append_assoc,List.cons_append] at this ⊢
  exact this.symm
theorem pathAt_joinMsg_iff {μ n m κ':ℕ} (hn:n=m + κ') (q:Column μ) (fs:List E)
    (g:(Fin m→Bool)→(Fin κ'→Bool)→E) :
    PathAt q fs (fun (_:Fin 0→Bool) ↦ joinMsg hn g)↔PathAt q fs g:=by
  subst hn
  constructor
  · intro h u x
    have:=h Fin.elim0 (Fin.append u x)
    simpa [joinMsg,bitsL_append] using this
  · intro h u p
    simp only [bitsL_zero,List.append_nil,joinMsg,Fin.cast_eq_self]
    rw [h,List.append_assoc,← bitsL_append]
    congr 3
    funext i
    simpa using congrFun (Fin.append_castAdd_natAdd (f:=p)) i
theorem pathAt_rootMsg_iff {μ:ℕ} (hμ:laneBits≤μ) (q q':Column μ) :
    PathAt q [] (rootMsg q')↔q'=q:=by
  constructor
  · intro h
    refine eq_of_blockOf_eq hμ fun u ↦ funext fun x ↦ ?_
    have:=h ((bitsEquiv laneBits).symm u) x
    rw [List.nil_append,qMle_bitsL] at this
    simpa [rootMsg] using this
  · rintro rfl u x
    rw [List.nil_append,qMle_bitsL]
theorem violR_of_viol (P:LevelCode) {μ m:ℕ} (Gd:Set (Column μ)) (fs:List E)
    {O:(Fin m→Bool)→Fin P.n→E} {Φ:List E→E} {σ:E} (h:Viol P O Φ σ) :
    ViolR P Gd fs O Φ σ :=
  fun V hV _ ↦ h V hV
open Classical in
theorem card_foldStep_bad_le_R (P:LevelCode) {μ m:ℕ} (Gd:Set (Column μ)) (fs:List E)
    (Φ:List E→E) (hΦ:IsMultiaffine (m + 1 + P.κ) Φ) (O:ℕ→Fin P.n→E)
    (σ c₀ c₁ c₂:E) (hσ:polyEval [c₀,c₁,c₂] 0 + polyEval [c₀,c₁,c₂] 1=σ)
    (hviol:ViolR P Gd fs (rowsOf (m + 1) O) Φ σ) :
    (univ.filter fun s ↦ ¬ ViolR P Gd (fs ++ [s]) (rowsOf m (foldN s O)) (fun r ↦ Φ (s :: r))
        (polyEval [c₀,c₁,c₂] s)).card ≤
      2 * P.listMax + 2 ^ m * P.mcaMax:=by
  classical
  set Q:=rowsOf (m + 1) O
  set L:=(iList P.code P.thr Q).filter fun V ↦ Tracked Gd fs (decode P V)
  let B₁:Finset E:=univ.filter fun s ↦
    ∃ V∈L,polyEval [c₀,c₁,c₂] s=claimSum (fun r ↦ Φ (s :: r)) (foldRows s (decode P V))
  have hB₁:B₁.card≤2 * P.listMax:=by
    refine (card_filter_exists_le L _ (N:=2) fun V hV ↦
      card_sumcheck_bad_le Φ hΦ (decode P V) σ c₀ c₁ c₂ hσ
        (hviol V (Finset.mem_filter.mp hV).1 (Finset.mem_filter.mp hV).2)).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (P.card_iList_le Q))
  have hB₂:(foldBad P.code P.thr (consRows Q)).card≤2 ^ m * P.mcaMax:=by
    have:=P.card_foldBad_le (consRows Q)
    simpa using this
  refine (Finset.card_le_card fun s hs ↦ ?_).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hB₁ hB₂))
  rw [Finset.mem_union]
  by_contra hgood
  push Not at hgood
  obtain ⟨hs₁,hs₂⟩:=hgood
  refine (Finset.mem_filter.mp hs).2 fun V' hV' htr ↦ ?_
  rw [rowsOf_foldN] at hV'
  have hlist:=not_not.mp ((not_congr (mem_foldBad _ _ _ s)).mp hs₂)
  rw [hlist] at hV'
  obtain ⟨W',hW',rfl⟩:=Finset.mem_image.mp hV'
  rw [← consRows_unconsRows W',consRows_mem_iList] at hW'
  rw [← consRows_unconsRows W',decode_fold P ((mem_iList _ _ _ _).mp hW').1] at htr ⊢
  intro heq
  exact hs₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,
    Finset.mem_filter.mpr ⟨hW',fun q hq hp ↦ htr q hq (pathAt_fold hp s)⟩,heq.symm⟩)
def ConsAt (P:LevelCode) (ℓ j:ℕ) (cs:List (ℕ × ℕ × Word)) (fs:List E) {μ:ℕ}
    (q:Column μ):Prop :=
  ∃ V∈iList P.code P.thr (rowsOf ℓ (laneO j cs P.n)),PathAt q fs (decode P V)
def gdNext (P:LevelCode) (ℓ j:ℕ) (cs:List (ℕ × ℕ × Word)) (fs:List E) {μ:ℕ}
    (Gd:Set (Column μ)):Set (Column μ) :=
  {q | q∈Gd∧ConsAt P ℓ j cs fs q}
theorem tracked_gdNext_iff (P:LevelCode) (ℓ j:ℕ) (cs:List (ℕ × ℕ × Word)) (fs:List E)
    {μ:ℕ} (Gd:Set (Column μ)) {V:(Fin ℓ→Bool)→Fin P.n→E}
    (hV:V∈iList P.code P.thr (rowsOf ℓ (laneO j cs P.n))) :
    Tracked (gdNext P ℓ j cs fs Gd) fs (decode P V)↔Tracked Gd fs (decode P V):=by
  constructor
  · intro h q hq hp
    exact h q ⟨hq,V,hV,hp⟩ hp
  · intro h q hq
    exact h q hq.1
def gdFinal (codes:ℕ→LevelCode) (cs:List (ℕ × ℕ × Word)) (fs:List E) {μ:ℕ} :
    ℕ→ℕ→List Whir.Level→Set (Column μ)→Set (Column μ)
  | _,_,[],Gd => Gd
  | _,_,[_],Gd => Gd
  | i,pre,level :: next :: rest,Gd =>
    gdFinal codes cs fs (i + 1) (pre + level.fold) (next :: rest)
      (gdNext (codes (i + 1)) next.fold (i + 1) cs (fs.take (pre + level.fold)) Gd)
def finInfo:ℕ→ℕ→List Whir.Level→ℕ × ℕ × ℕ
  | i,pre,[] => (i,pre,0)
  | i,pre,[level] => (i,pre,level.fold)
  | i,pre,level :: next :: rest => finInfo (i + 1) (pre + level.fold) (next :: rest)
def gdRoot {μ:ℕ} (P₀:LevelCode) (Good:Column μ→Prop) (cs:List (ℕ × ℕ × Word)) :
    Set (Column μ) :=
  {q | q∈Candidates μ P₀.R P₀.thr (wordOf cs 0)∧Good q}
def GoodRes (P:LevelCode) (i:ℕ) {μ:ℕ} (Gd:Set (Column μ)) (r:WhirStateT × List E)
    (res:List E) (cs:List (ℕ × ℕ × Word)):Prop :=
  (fun _:Fin 0→Bool ↦ enc P.κ P.R (resMsg res)) ∈
      iList P.code P.thr (fun _:Fin 0→Bool ↦ foldedW i P r cs) ∧
    ∃ q∈Gd,∀ x:Fin P.κ→Bool,resMsg res x=qMle q (r.1.folds ++ bitsL x)
def PostR (μ ℓ₀:ℕ) (w:List E→E) (codes:ℕ→LevelCode) (c₀ n₀:ℕ) (i pre:ℕ)
    (levels:List Whir.Level) (Gd:Set (Column μ))
    (a:(WhirStateT × List E) × List E) (h:List Ev):Prop :=
  let cs:=viewC c₀ n₀ (commits h)
  let f:=finInfo i pre levels
  GoodRes (codes f.1) f.1 (gdFinal codes cs a.1.1.folds i pre levels Gd) a.1 a.2 cs ∨
    ResC μ ℓ₀ w f.1 (codes f.1) f.2.2 f.2.1 a.1 a.2 cs
end
end LeanVM.Protocol.Whir.Sound
end

-- LvmWhirFoldsR.lean
section
/-
  LeanVM.Protocol.Whir.Sound (lvm2: the fold rounds with the relativised doom)
-/



namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir LeanVM.Protocol.EndToEnd VerifierProgram Finset
section
variable (μ ℓ₀:ℕ) (w:List E→E) (i:ℕ) (P:LevelCode) (ℓ pre:ℕ) (Gd:Set (Column μ))
def FoldInvR (s:WhirStateT) (lf:List E) (cs:List (ℕ × ℕ × Word)):Prop :=
  s.folds.length=pre + lf.length∧lf.length≤ℓ∧P.κ + pre + ℓ=μ∧GluedOK μ s ∧
    QuadOK s.quad s.target ∧
    ViolR P Gd s.folds (rowsOf (ℓ - lf.length) (foldsN lf (laneO i cs P.n))) (runW w ℓ₀ s) s.target
def FoldMidR (s:WhirStateT) (lf:List E) (c:E) (cs:List (ℕ × ℕ × Word)):Prop :=
  s.folds.length=pre + lf.length∧lf.length < ℓ∧P.κ + pre + ℓ=μ∧GluedOK μ s ∧
    ViolR P Gd (s.folds ++ [c])
      (rowsOf (ℓ - (lf.length + 1)) (foldsN (lf ++ [c]) (laneO i cs P.n)))
      (fun r ↦ runW w ℓ₀ s (c :: r)) (polyEval s.quad c)
def LevelPreR (s:WhirStateT) (cs:List (ℕ × ℕ × Word)):Prop :=
  FoldInvR μ ℓ₀ w i P ℓ pre Gd s [] cs∧ShapeOK i P ℓ cs
def AfterFoldR (r:WhirStateT × List E) (cs:List (ℕ × ℕ × Word)):Prop :=
  (FoldInvR μ ℓ₀ w i P ℓ pre Gd r.1 r.2 cs∧ShapeOK i P ℓ cs)∧r.2.length=ℓ
variable {μ ℓ₀ w i P ℓ pre Gd}
open Classical in
theorem card_foldBad_le_eFoldR (hw:IsMultiaffine μ w) (hℓ₀:ℓ₀≤μ) (s:WhirStateT)
    (lf:List E) (hlf:lf.length < ℓ) (cs:List (ℕ × ℕ × Word))
    (hI:FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf cs) :
    (univ.filter fun c ↦ ¬ FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c cs).card ≤
      2 * P.listMax + 2 ^ (ℓ - 1) * P.mcaMax:=by
  obtain ⟨hlen,-,hκ,hg,⟨c₀,c₁,c₂,hq,hσ⟩,hviol⟩:=hI
  set m:=ℓ - (lf.length + 1) with hm
  have hm1:ℓ - lf.length=m + 1:=by (clear * - hlf hlen; omega)
  have hma:IsMultiaffine (m + 1 + P.κ) (runW w ℓ₀ s):=by
    have:=isMultiaffine_runW hw hℓ₀ s (by (clear * - hlf hlen hκ; omega)) hg
    rwa [show μ - s.folds.length=m + 1 + P.κ by (clear * - hlf hlen hκ hm1; omega)] at this
  rw [hm1] at hviol
  rw [hq] at hσ
  have hstep:=card_foldStep_bad_le_R P Gd s.folds (runW w ℓ₀ s) hma
    (foldsN lf (laneO i cs P.n)) s.target c₀ c₁ c₂ hσ hviol
  refine (Finset.card_le_card fun c hc ↦ ?_).trans (hstep.trans ?_)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,FoldMidR,not_and] at hc ⊢
    intro hv
    refine hc hlen hlf hκ hg ?_
    rw [hq]
    rwa [foldsN,List.foldl_append,List.foldl_cons,List.foldl_nil]
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
      (by (clear * - hlf hlen hm1; omega)))) _
open Classical in
theorem avg_foldBad_leR (hw:IsMultiaffine μ w) (hℓ₀:ℓ₀≤μ) (s:WhirStateT)
    (lf:List E) (hlf:lf.length < ℓ) (cs:List (ℕ × ℕ × Word))
    (hI:FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf cs) :
    (Fintype.card E:ENNReal)⁻¹ *
      ((univ.filter fun c ↦ ¬ FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c cs).card:ENNReal) ≤
        eFold P ℓ:=by
  rw [eFold,ENNReal.div_eq_inv_mul]
  gcongr
  exact_mod_cast card_foldBad_le_eFoldR hw hℓ₀ s lf hlf cs hI
theorem foldInvR_step (s:WhirStateT) (lf:List E) (c:E) (cs:List (ℕ × ℕ × Word))
    (quad:List E) (hmid:FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c cs)
    (hq:QuadOK quad (polyEval s.quad c)) :
    FoldInvR μ ℓ₀ w i P ℓ pre Gd
      { s with target:=polyEval s.quad c,quad:=quad,folds:=s.folds ++ [c] }
      (lf ++ [c]) cs:=by
  obtain ⟨hlen,hlf,hκ,hg,hviol⟩:=hmid
  refine ⟨by simp [hlen]; (clear * -; first | decide | (simp only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]; done) | ring1 | omega),by simp; (clear * - hlf; omega),hκ,fun g hgm ↦ ?_,hq,?_⟩
  · obtain ⟨h1,h2⟩:=hg g hgm
    exact ⟨by simp; (clear * - hlen hκ h1; omega),h2⟩
  · have hfun:=funext (runW_fold w ℓ₀ s c (polyEval s.quad c) quad
      fun g hgm ↦ (hg g hgm).1)
    rw [hfun,List.length_append,List.length_singleton]
    exact hviol
variable (μ ℓ₀ w i P ℓ pre Gd)
noncomputable def foldRoundsSpecR {εmax:ENNReal}
    (V:List (ℕ × ℕ × Word)→List (ℕ × ℕ × Word)) (X:CInv) (hw:IsMultiaffine μ w)
    (hℓ₀:ℓ₀≤μ) (hε:eFold P ℓ≤εmax) :
    (n:ℕ)→(s:WhirStateT)→(lf:List E) →
      Spec (foldRoundsT n s lf)
        (fun h ↦ (FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf (V (commits h))∧X (commits h)) ∧
          lf.length + n=ℓ)
        (fun r h ↦ (FoldInvR μ ℓ₀ w i P ℓ pre Gd r.1 r.2 (V (commits h))∧X (commits h)) ∧
          r.2.length=ℓ)
        εmax (eFold P ℓ) 0
  | 0,s,lf => (Spec.ret (s,lf)).mono (fun _ h ↦ ⟨h.1,by simpa using h.2⟩)
      (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  | n + 1,s,lf =>
    ((Spec.sampleE (Pre:=fun h ↦ (FoldInvR μ ℓ₀ w i P ℓ pre Gd s lf (V (commits h)) ∧
          X (commits h))∧lf.length + (n + 1)=ℓ)
        (Post:=fun c h ↦ (FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c (V (commits h)) ∧
          X (commits h))∧lf.length + (n + 1)=ℓ) (εmax:=εmax) (T:=0) (eFold P ℓ)
        fun h₀ hp ↦ by
        refine le_trans ?_ (avg_foldBad_leR hw hℓ₀ s lf (by omega) (V (commits h₀)) hp.1.1)
        gcongr with c
        intro hm
        simp only [commits_sample]
        exact ⟨⟨hm,hp.1.2⟩,hp.2⟩).bind' fun c ↦
      (roundPolyInv (fun cs ↦ (FoldMidR μ ℓ₀ w i P ℓ pre Gd s lf c (V cs)∧X cs) ∧
          lf.length + (n + 1)=ℓ) (polyEval s.quad c) (T:=eFold P ℓ) hε).bind' fun quad ↦
        (foldRoundsSpecR V X hw hℓ₀ hε n
          { s with target:=polyEval s.quad c,quad:=quad,folds:=s.folds ++ [c] }
          (lf ++ [c])).mono
          (fun h hp ↦ ⟨⟨foldInvR_step s lf c (V (commits h)) quad hp.2.1.1 hp.1,hp.2.1.2⟩,by
            simp; omega⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl
variable {μ ℓ₀ w i P ℓ pre Gd}
theorem goodRes_or_resC {r:WhirStateT × List E} {res:List E} {cs:List (ℕ × ℕ × Word)}
    (h:AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs)
    (hres:res.length=2 ^ (μ - r.1.folds.length)) :
    GoodRes P i Gd r res cs∨ResC μ ℓ₀ w i P ℓ pre r res cs:=by
  obtain ⟨⟨⟨h1,h2,h3,h4,h5,hviol⟩,hsh⟩,hlf⟩:=h
  rw [hlf,Nat.sub_self,rowsOf_zero] at hviol
  by_cases hmem:(fun _:Fin 0→Bool ↦ enc P.κ P.R (resMsg res)) ∈
      iList P.code P.thr (fun _:Fin 0→Bool ↦ foldedW i P r cs)
  · by_cases htr:Tracked Gd r.1.folds
        (decode P (fun _:Fin 0→Bool ↦ enc P.κ P.R (resMsg res)))
    ·
      refine Or.inr ⟨⟨hres,⟨h1,h2,h3,h4,h5⟩,hsh,hlf⟩,Or.inl ?_⟩
      have:=hviol _ hmem htr
      rwa [decode_enc P (fun _ ↦ resMsg res),claimSum_zero] at this
    ·
      refine Or.inl ⟨hmem,?_⟩
      simp only [Tracked,not_forall,not_not] at htr
      obtain ⟨q,hq,hp⟩:=htr
      rw [decode_enc P (fun _ ↦ resMsg res)] at hp
      exact ⟨q,hq,fun x ↦ by simpa using hp Fin.elim0 x⟩
  · exact Or.inr ⟨⟨hres,⟨h1,h2,h3,h4,h5⟩,hsh,hlf⟩,Or.inr hmem⟩
end
def WhirPreR (cfg:UdConfig) (P₀:LevelCode) (Good:Column cfg.μ→Prop) (w:List E→E)
    (t:E) (cs:List (ℕ × ℕ × Word)):Prop :=
  cfg.c₀ < cfg.n₀∧cs.length=cfg.n₀ ∧
    (∃ W,cs[cfg.c₀]? = some (P₀.κ + P₀.R,2 ^ laneBits,W)∧WellShaped (2 ^ laneBits) W) ∧
    ∀ q∈Candidates cfg.μ P₀.R P₀.thr (wordOf cs cfg.c₀),¬ Good q →
      ¬ StackClaim.Holds cfg.μ (w,t) q
def StackedPreR (cfg:UdConfig) (P₀:LevelCode) (Good:Column cfg.μ→Prop)
    (claims:List StackClaim) (cs:List (ℕ × ℕ × Word)):Prop :=
  cfg.c₀ < cfg.n₀∧cs.length=cfg.n₀ ∧
    (∃ W,cs[cfg.c₀]? = some (P₀.κ + P₀.R,2 ^ laneBits,W)∧WellShaped (2 ^ laneBits) W) ∧
    ∀ q∈Candidates cfg.μ P₀.R P₀.thr (wordOf cs cfg.c₀),¬ Good q →
      ∃ c∈claims,¬ StackClaim.Holds cfg.μ c q
theorem levelPre_zeroR {cfg:UdConfig} (P₀:LevelCode) (hκ:P₀.κ=cfg.μ - laneBits)
    (hμ:laneBits≤cfg.μ) (Good:Column cfg.μ→Prop) (w:List E→E) (t:E)
    (quad:List E) (cs:List (ℕ × ℕ × Word)) (hpre:WhirPreR cfg P₀ Good w t cs)
    (hq:QuadOK quad t) :
    LevelPreR cfg.μ laneBits w 0 P₀ laneBits 0 (gdRoot P₀ Good (viewC cfg.c₀ cfg.n₀ cs))
      ⟨t,quad,[],[]⟩ (viewC cfg.c₀ cfg.n₀ cs):=by
  obtain ⟨hc,hlen,hW,hcand⟩:=hpre
  obtain ⟨hsh,hwo⟩:=shapeOK_viewC_start hc hlen hW
  refine ⟨⟨by simp,by simp,by (clear * - hκ hμ; omega),by simp [GluedOK],hq,?_⟩,hsh⟩
  rw [← hwo] at hcand
  generalize viewC cfg.c₀ cfg.n₀ cs=cs' at hcand ⊢
  rcases P₀ with ⟨κ,R',h64,hκ1,hR1,thr,lM,mM,facts⟩
  simp only at hκ
  subst hκ
  intro V hV htr
  simp only [List.length_nil,Nat.sub_zero,foldsN,List.foldl_nil] at hV
  have hV':V∈iList (rsCode (domain (cfg.μ - laneBits) R' h64) (2 ^ (cfg.μ - laneBits)))
      (LevelCode.thr ⟨cfg.μ - laneBits,R',h64,hκ1,hR1,thr,lM,mM,facts⟩)
      (rowsOf laneBits (laneO 0 cs' (2 ^ (cfg.μ - laneBits + R')))):=hV
  rw [rowsOf_laneO_zero,mem_iList_comp _ _ (bitsEquiv laneBits)] at hV'
  clear hV
  have hV:=hV'
  simp only [Equiv.apply_symm_apply] at hV
  obtain ⟨q,hqc,hVq⟩:=exists_candidate_of_mem_iList hμ h64
    (LevelCode.two_pow_le_thr ⟨cfg.μ - laneBits,R',h64,hκ1,hR1,thr,lM,mM,facts⟩) hV
  have hVe:V=fun u ↦ enc (cfg.μ - laneBits) R' (blockOf q (bitsEquiv laneBits u)):=by
    funext u
    have:=congrFun hVq (bitsEquiv laneBits u)
    simpa [encStack] using this
  have hdec:decode ⟨cfg.μ - laneBits,R',h64,hκ1,hR1,thr,lM,mM,facts⟩ V =
      fun u ↦ blockOf q (bitsEquiv laneBits u):=by
    rw [hVe]
    exact decode_enc ⟨cfg.μ - laneBits,R',h64,hκ1,hR1,thr,lM,mM,facts⟩ _
  have hrun:runW w laneBits ⟨t,quad,[],[]⟩=fun r ↦ w (rotL laneBits r):=by
    funext r
    simp [runW]
  have hgood : ¬ Good q:=fun hg ↦ htr q ⟨hqc,hg⟩ (by
    rw [hdec]
    exact (pathAt_rootMsg_iff hμ q q).mpr rfl)
  rw [hdec,hrun,claimSum_encStack hμ]
  exact hcand q hqc hgood
open Classical in
theorem card_batch_bad_le_R {μ R:ℕ} (P₀:LevelCode) (hκ:P₀.κ=μ - laneBits)
    (hR:P₀.R=R) (hμ:laneBits≤μ) (Good:Column μ→Prop) (claims:List StackClaim)
    (W₀:Word)
    (hviol : ∀ q∈Candidates μ R P₀.thr W₀,¬ Good q → ∃ c∈claims,¬ StackClaim.Holds μ c q) :
    (univ.filter fun ρ:E ↦ ∃ q∈Candidates μ R P₀.thr W₀,¬ Good q ∧
        StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
          (claims.map fun c ↦ c.1 point),dot (powers ρ claims.length) (claims.map (·.2))) q).card ≤
      P₀.listMax * (claims.length - 1):=by
  rcases P₀ with ⟨κ,R',h64,hκ1,hR1,thr,lM,mM,facts⟩
  simp only at hκ hR
  subst hκ hR
  set P₀:LevelCode:=⟨μ - laneBits,R',h64,hκ1,hR1,thr,lM,mM,facts⟩
  set L:=iList (rsCode (domain (μ - laneBits) R' h64) (2 ^ (μ - laneBits))) P₀.thr
    (laneWord μ R' W₀)
  let d:Column μ→Fin claims.length→E:=fun q k ↦
    (∑ j:Fin (2 ^ μ),claims[k].1 (boolPoint μ j) * ofK (q.values.getD j 0)) - claims[k].2
  have hhold : ∀ ρ q,StackClaim.Holds μ (fun point ↦ dot (powers ρ claims.length)
      (claims.map fun c ↦ c.1 point),dot (powers ρ claims.length) (claims.map (·.2))) q ↔
      ∑ k:Fin claims.length,d q k * ρ ^ (k:ℕ)=0:=by
    intro ρ q
    simp only [StackClaim.Holds,dot_powers_map]
    exact batch_iff (fun k j ↦ claims[k].1 (boolPoint μ j)) (fun j ↦ ofK (q.values.getD j 0))
      (fun k ↦ claims[k].2) ρ
  refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans ((card_filter_exists_le L (fun
      (V:Fin (2 ^ laneBits)→Fin (2 ^ (μ - laneBits + R'))→E) (ρ:E) ↦
      ∃ q∈Candidates μ R' P₀.thr W₀,¬ Good q∧encStack μ R' q=V ∧
        ∑ k:Fin claims.length,d q k * ρ ^ (k:ℕ)=0) (N:=claims.length - 1)
      fun V _ ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hρ ⊢
    obtain ⟨q,hq,hng,hh⟩:=hρ
    exact ⟨encStack μ R' q,mem_iList_of_candidate h64 hq,q,hq,hng,rfl,(hhold ρ q).mp hh⟩
  · by_cases hex : ∃ q∈Candidates μ R' P₀.thr W₀,¬ Good q∧encStack μ R' q=V
    · obtain ⟨q₀,hq₀,hng₀,rfl⟩:=hex
      obtain ⟨c,hc,hnot⟩:=hviol q₀ hq₀ hng₀
      obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hc
      have hd : ∃ k,d q₀ k≠0:=⟨⟨k,hk⟩,by
        simp only [d,sub_ne_zero]
        exact hnot⟩
      refine (Finset.card_le_card fun ρ hρ ↦ ?_).trans (card_powerBatch_eq_zero_le (d q₀) hd)
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hρ ⊢
      obtain ⟨q,-,-,hqV,hz⟩:=hρ
      rwa [encStack_injective hμ h64 hqV] at hz
    · refine le_trans (Finset.card_le_card (t := ∅) fun ρ hρ ↦ ?_) (by simp)
      rw [Finset.mem_filter] at hρ
      obtain ⟨q,hq,hng,hqV,-⟩:=hρ.2
      exact absurd ⟨q,hq,hng,hqV⟩ hex
  · exact Nat.mul_le_mul_right _ (P₀.card_iList_le _)
end LeanVM.Protocol.Whir.Sound
end

-- LvmWhirPrefixJ.lean
section
/-
  LeanVM.Protocol.Whir.Sound (lvm2: the WHIR opening with OOD samples, cut at the residual)
-/




namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram
section
def whirPrefixJ (logN per c₀ n₀ g:ℕ) :
    ℕ→List Whir.Level→WhirStateT→VerifierProgram ((WhirStateT × List E) × List E)
  | _,[],_ => VerifierProgram.fail
  | _,[level],s =>
    (foldRoundsT level.fold s []).bind fun r ↦
      (readScalars (2 ^ (logN - r.1.folds.length))).bind fun res ↦ VerifierProgram.ret (r,res)
  | index,level :: next :: rest,s => do
    let (s,levelFolds) ← foldRoundsT level.fold s []
    let messageLog:=logN - s.folds.length
    VerifierProgram.readCommitment (messageLog - next.fold + next.logInvRate) (3 * 2 ^ next.fold)
    let oodPoint ← VerifierProgram.sampleChallenges messageLog
    let oodValue ← VerifierProgram.readScalar
    let oodIntro ← sumcheckRoundPoly 3 oodValue none
    grindPre g
    powCheck g
    let queries ← samplePositions per (messageLog + level.logInvRate) level.queries
    let lam ← VerifierProgram.sampleChallenge
    let queryWeights:=powers lam queries.length
    let words ← VerifierProgram.queryOpenings (cidx c₀ n₀ index) queries
    let rows:List (List E) :=
      if index=0 then words.map fun row ↦ row.reverse.map ofK else words.map extRow
    let enforced:=enforcedSum rows levelFolds queryWeights
    let intro ← sumcheckRoundPoly 3 enforced none
    whirPrefixJ logN per c₀ n₀ g (index + 1) (next :: rest)
      (glueT lam s [(oodValue,oodIntro,fun x ↦ eqEval oodPoint x),
        (enforced,intro,fun x ↦ Verifier.inducedWeight messageLog queries queryWeights x)])
section Program
variable (μ ℓ₀ per c₀ n₀ g:ℕ) (dir:Bool) (w:List E→E) (i:ℕ) (level next:Whir.Level)
  (rest:List Whir.Level)
def finSuffixJ (a:(WhirStateT × List E) × List E):VerifierProgram Unit :=
  (grindPre g).bind fun _ ↦ (powCheck g).bind fun _ ↦
  (samplePositions per (μ - a.1.1.folds.length + level.logInvRate) level.queries).bind fun qs ↦
  sampleChallenge.bind fun lam ↦ (queryOpenings (cidx c₀ n₀ i) qs).bind fun words ↦
    finFinish μ ℓ₀ dir w i level a.1 a.2 qs lam words
def midFinishPJ (r:WhirStateT × List E) (z:List E) (y:E) (hy:List E) (qs:List ℕ)
    (lam:E) (words:List (List K)):VerifierProgram ((WhirStateT × List E) × List E) :=
  (sumcheckRoundPoly 3 (enfOf i r.2 qs lam words) none).bind fun hq ↦
    whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) (glueMid μ i r z y hy qs lam words hq)
def midTailPJ (r:WhirStateT × List E):VerifierProgram ((WhirStateT × List E) × List E) :=
  (readCommitment (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold)).bind
    fun _ ↦
  (sampleChallenges (μ - r.1.folds.length)).bind fun z ↦ readScalar.bind fun y ↦
  (sumcheckRoundPoly 3 y none).bind fun hy ↦
  (grindPre g).bind fun _ ↦ (powCheck g).bind fun _ ↦
  (samplePositions per (μ - r.1.folds.length + level.logInvRate) level.queries).bind fun qs ↦
  sampleChallenge.bind fun lam ↦ (queryOpenings (cidx c₀ n₀ i) qs).bind fun words ↦
    midFinishPJ μ per c₀ n₀ g i next rest r z y hy qs lam words
theorem whirPrefixJ_mid (s:WhirStateT) :
    whirPrefixJ μ per c₀ n₀ g i (level :: next :: rest) s =
      (foldRoundsT level.fold s []).bind fun r ↦ midTailPJ μ per c₀ n₀ g i level next rest r :=
  rfl
theorem whirPrefixJ_one (s:WhirStateT) :
    whirPrefixJ μ per c₀ n₀ g i [level] s =
      (foldRoundsT level.fold s []).bind fun r ↦
        (readScalars (2 ^ (μ - r.1.folds.length))).bind fun res ↦ VerifierProgram.ret (r,res) :=
  rfl
theorem midTailPJ_bind (r:WhirStateT × List E)
    (hK : ∀ s',(whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s').bind
        (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w (finInfo (i + 1) 0 (next :: rest)).1
          ((next :: rest).getLast (List.cons_ne_nil _ _))) =
      whirLevelsJ μ ℓ₀ per c₀ n₀ g dir w (i + 1) (next :: rest) s') :
    (midTailPJ μ per c₀ n₀ g i level next rest r).bind
        (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w (finInfo (i + 1) 0 (next :: rest)).1
          ((next :: rest).getLast (List.cons_ne_nil _ _))) =
      midTailJ μ ℓ₀ per c₀ n₀ g dir w i level next rest r:=by
  simp only [midTailPJ,midFinishPJ,midTailJ,midFinishJ,VerifierProgram.bind_assoc,hK]
end Program
theorem finInfo_fst (i:ℕ) : ∀ (pre pre':ℕ) (levels:List Whir.Level),
    (finInfo i pre levels).1=(finInfo i pre' levels).1:=by
  intro pre pre' levels
  induction levels generalizing i pre pre' with
  | nil => rfl
  | cons level rest ih =>
    cases rest with
    | nil => rfl
    | cons next rest => exact ih (i + 1) (pre + level.fold) (pre' + level.fold)
theorem whirLevelsJ_eq_prefix (μ ℓ₀ per c₀ n₀ g:ℕ) (dir:Bool) (w:List E→E) :
    ∀ (index pre:ℕ) (levels:List Whir.Level) (hne:levels≠[]) (s:WhirStateT),
      whirLevelsJ μ ℓ₀ per c₀ n₀ g dir w index levels s =
        (whirPrefixJ μ per c₀ n₀ g index levels s).bind
          (finSuffixJ μ ℓ₀ per c₀ n₀ g dir w (finInfo index pre levels).1 (levels.getLast hne))
  | _,_,[],hne,_ => (hne rfl).elim
  | index,pre,[level],_,s => by
    rw [whirLevelsJ_one,whirLevels_fin,whirPrefixJ_one]
    simp only [finProg,finTail,finInfo,List.getLast_singleton,VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind]
    rfl
  | index,pre,level :: next :: rest,_,s => by
    rw [whirLevelsJ_mid,whirPrefixJ_mid,midProgJ,VerifierProgram.bind_assoc]
    have hfin:(finInfo index pre (level :: next :: rest)).1=(finInfo (index + 1) 0 (next :: rest)).1 :=
      finInfo_fst (index + 1) (pre + level.fold) 0 (next :: rest)
    rw [hfin]
    congr 1
    funext r
    exact (midTailPJ_bind μ ℓ₀ per c₀ n₀ g dir w index level next rest r fun s' ↦
      (whirLevelsJ_eq_prefix μ ℓ₀ per c₀ n₀ g dir w (index + 1) 0 (next :: rest) _ s').symm).symm
def stackPrefixJ (cfg:WhirConfig) (claims:List StackClaim) :
    VerifierProgram (E × ((WhirStateT × List E) × List E)) :=
  sampleChallenge.bind fun ρ ↦
    (sumcheckRoundPoly 3 (dot (powers ρ claims.length) (claims.map (·.2))) none).bind fun quad ↦
      (whirPrefixJ cfg.μ cfg.per cfg.c₀ cfg.n₀ cfg.grind 0 cfg.levels
        ⟨dot (powers ρ claims.length) (claims.map (·.2)),quad,[],[]⟩).bind fun a ↦
        VerifierProgram.ret (ρ,a)
def stackSuffixJ (cfg:WhirConfig) (claims:List StackClaim) (hne:cfg.levels≠[])
    (x:E × ((WhirStateT × List E) × List E)):VerifierProgram Unit :=
  finSuffixJ cfg.μ ((cfg.levels.head?.map (·.fold)).getD 0) cfg.per cfg.c₀ cfg.n₀ cfg.grind
    cfg.direct (fun point ↦ dot (powers x.1 claims.length) (claims.map fun c ↦ c.1 point))
    (finInfo 0 0 cfg.levels).1 (cfg.levels.getLast hne) x.2
theorem verifyStackedJ_eq_prefix (cfg:WhirConfig) (hood:cfg.ood=true) (hne:cfg.levels≠[])
    (claims:List StackClaim) :
    verifyStackedJ cfg claims=(stackPrefixJ cfg claims).bind (stackSuffixJ cfg claims hne):=by
  simp only [verifyStackedJ,verifyWhirJ,hood,↓reduceIte,stackPrefixJ,stackSuffixJ,bind_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  congr 1
  funext ρ
  congr 1
  funext quad
  exact whirLevelsJ_eq_prefix _ _ _ _ _ _ _ _ 0 0 cfg.levels hne _
theorem query_bindG' {β:Type} (per g c d t:ℕ)
    (k:List ℕ→E→List (List K)→VerifierProgram β) :
    ((powCheck g).bind fun _ ↦ (samplePositions per d t).bind fun qs ↦
      sampleChallenge.bind fun lam ↦ (queryOpenings c qs).bind fun words ↦ k qs lam words) =
      (queryFragG g per d t c).bind fun gg ↦ k gg.1 gg.2.1 gg.2.2:=by
  simp only [queryFragG,queryFrag,bind_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
variable {α β:Type}
theorem after_bind_ret' {p:VerifierProgram α} {f:α→VerifierProgram β} {l:List Ev} {b:β}
    (h:(p.bind f).after l=some (.ret b)) :
    ∃ a l₁ l₂,l=l₁ ++ l₂∧p.after l₁=some (.ret a)∧(f a).after l₂=some (.ret b):=by
  rcases after_bind_cases f h with ⟨q,hq,he⟩ | ⟨a,l₁,l₂,rfl,h1,-,h2⟩
  · cases q with
    | ret a => exact ⟨a,l,[],by simp,hq,by simpa [after] using he.symm⟩
    | _ => simp [VerifierProgram.bind] at he
  · exact ⟨a,l₁,l₂,rfl,h1,h2⟩
theorem foldRoundsT_folds_prefix : ∀ (n:ℕ) (s:WhirStateT) (lf:List E) {l:List Ev}
    {r:WhirStateT × List E},(foldRoundsT n s lf).after l=some (.ret r) →
      s.folds <+: r.1.folds
  | 0,s,lf,l,r,h => by
    cases l with
    | nil => simp [foldRoundsT,VerifierProgram.after] at h; subst h; exact List.prefix_refl _
    | cons e es => cases e <;> simp [foldRoundsT,VerifierProgram.after] at h
  | n + 1,s,lf,l,r,h => by
    unfold foldRoundsT at h
    obtain ⟨c,l₁,l₂,-,-,h2⟩:=after_bind_ret' (p:=sampleChallenge) h
    obtain ⟨quad,m₁,m₂,-,-,h4⟩:=after_bind_ret' h2
    exact (List.prefix_append _ _).trans (foldRoundsT_folds_prefix n _ _ h4)
end
end LeanVM.Protocol.Whir.Sound
end

-- LvmWhirMidR.lean
section
-- New for lvm2 (WP JB-L, J2): a WHIR level with a next commitment under the relativised doom, the twin of
-- `LvmWhirMidJ` (itself ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/{LevelMid,LevelMidSpec}.lean`,
-- formal rev 0b850750) on the program cut at the residual (`LvmWhirPrefixJ`). Changed against `LvmWhirMidJ`: the
-- doom is `ViolR` for a good set `Gd`, the next level starts from `gdNext`, and the post is `PostR`.
/-
  LeanVM.Protocol.Whir.Sound.MidR
-/




section
-- New for lvm2 (WP JB-L, J2): the escapes at the level interface with an out-of-domain step for the relativised doom
-- (`ViolR`, `LvmWhirPathR`). Twins of `QueryGood`, `exists_agreeSet`, `card_lambda_bad_le`, `escRet_queryFrag_le`
-- (`LvmWhirEscapeJ`, ported from leanVM `formal/lean_vm/LeanVM/Protocol/Whir/Sound/Escape.lean`, formal rev 0b850750)
-- and `escRet_queryFragG_le` (`LvmWhirMidJ`): only the tracked members of the lists are counted; same bounds.
/-
  LeanVM.Protocol.Whir.Sound.EscapeR
  The escapes of a WHIR level interface with an out-of-domain step, relativised to the members
  that are on no path of the good set `Gd`.
-/
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
def QueryGoodR (P P':LevelCode) {m:ℕ} (hκ:P.κ=m + P'.κ) {μ:ℕ} (Gd:Set (Column μ))
    (fs:List E) (Q':(Fin m→Bool)→Fin P'.n→E) (C:Fin P.n→E) (Φ:List E→E) (σ:E)
    (z:List E) (y:E) (qs:List ℕ):Prop :=
  ∀ V∈iList P'.code P'.thr Q',Tracked Gd fs (decode P' V) →
    claimSum Φ (decode P' V)≠σ∨oodVal z (decode P' V)≠y ∨
      ∃ q∈qs,encAt P.κ P.R (joinMsg hκ (decode P' V)) q≠wordAt C q
theorem exists_agreeSet_R (P P':LevelCode) {m:ℕ} (hκ:P.κ=m + P'.κ) {μ:ℕ}
    (Gd:Set (Column μ)) (fs:List E)
    (Q':(Fin m→Bool)→Fin P'.n→E) (C:Fin P.n→E) (Φ:List E→E) (σ:E)
    (z:List E) (y:E) (hviol:ViolR P Gd fs (fun _:Fin 0→Bool ↦ C) Φ σ)
    (hsep:OodSep P' Q' z) :
    ∃ A:Finset (Fin P.n),A.card + 1≤P.thr ∧ ∀ qs:List ℕ,
      ¬ QueryGoodR P P' hκ Gd fs Q' C Φ σ z y qs → ∀ q∈qs,∀ h:q < P.n,
        (⟨q,h⟩:Fin P.n)∈A:=by
  classical
  by_cases hex : ∃ V∈iList P'.code P'.thr Q',Tracked Gd fs (decode P' V) ∧
      claimSum Φ (decode P' V)=σ∧oodVal z (decode P' V)=y
  · obtain ⟨V₀,hV₀,htr,hclaim,hood⟩:=hex
    set G:=joinMsg hκ (decode P' V₀)
    refine ⟨univ.filter fun x ↦ enc P.κ P.R G x=C x,?_,fun qs hqs q hq ↦ ?_⟩
    · by_contra hlt
      have hclose:P.thr≤(univ.filter fun x ↦ enc P.κ P.R G x=C x).card :=
        Nat.lt_succ_iff.mp (not_le.mp hlt)
      have htrG:Tracked Gd fs (decode P (fun _:Fin 0→Bool ↦ enc P.κ P.R G)):=by
        rw [decode_enc P (fun _ ↦ G)]
        exact fun q hq hp ↦ htr q hq ((pathAt_joinMsg_iff hκ q fs _).mp hp)
      have h:=hviol _ (mem_iList_of_close P C G hclose) htrG
      rw [decode_enc P (fun _ ↦ G),claimSum_zero] at h
      exact h (by rw [sum_joinMsg]; exact hclaim)
    · intro hlt
      simp only [QueryGoodR,not_forall,not_or,not_not,exists_prop,not_exists,not_and] at hqs
      obtain ⟨V,hV,-,hc,ho,hall⟩:=hqs
      have hVV:V=V₀:=by
        by_contra hne
        exact hsep V hV V₀ hV₀ hne (ho.trans hood.symm)
      subst hVV
      have h:=hall q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa [encAt,wordAt,LevelCode.n,hlt] using h⟩
  · refine ⟨∅,by simpa using Nat.succ_le_of_lt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _)
      P.two_pow_le_thr),fun qs hqs ↦ absurd ?_ hqs⟩
    intro V hV htr
    by_contra h
    simp only [not_or,not_not] at h
    exact hex ⟨V,hV,htr,h.1,h.2.1⟩
open Classical in
theorem card_lambda_bad_le_R (P P':LevelCode) {ℓ':ℕ} (hκ:P.κ=ℓ' + P'.κ) {μ:ℕ}
    (Gd:Set (Column μ)) (fs:List E)
    (Q':(Fin ℓ'→Bool)→Fin P'.n→E) (C:Fin P.n→E) (Φ:List E→E) (σ:E)
    (z:List E) (y:E) (qs:List ℕ) (hqs : ∀ q∈qs,q < P.n)
    (hgood:QueryGoodR P P' hκ Gd fs Q' C Φ σ z y qs) :
    (univ.filter fun lam:E ↦ ¬ ViolR P' Gd fs Q'
        (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * y + 1 * lam * lam *
          ∑ k:Fin qs.length,lam ^ (k:ℕ) * wordAt C qs[k])).card ≤
      (qs.length + 1) * P'.listMax:=by
  set L:=iList P'.code P'.thr Q'
  refine (Finset.card_le_card fun lam hlam ↦ ?_).trans
    ((card_filter_exists_le L (fun V lam ↦ Tracked Gd fs (decode P' V) ∧
        claimSum Φ (decode P' V) + lam * oodVal z (decode P' V) + lam * lam *
          ∑ k:Fin qs.length,lam ^ (k:ℕ) * encAt P.κ P.R (joinMsg hκ (decode P' V)) qs[k] =
        σ + lam * y + lam * lam * ∑ k:Fin qs.length,lam ^ (k:ℕ) * wordAt C qs[k])
      (N:=qs.length + 1) fun V hV ↦ ?_).trans ?_)
  · simp only [Finset.mem_filter,Finset.mem_univ,true_and,ViolR,not_forall,not_not,
      exists_prop] at hlam ⊢
    obtain ⟨V,hV,htr,heq⟩:=hlam
    refine ⟨V,hV,htr,?_⟩
    rw [claimSum_glue2,claimSum_inducedWeight P hκ qs hqs lam] at heq
    rw [oodVal]
    simpa only [one_mul] using heq
  · by_cases htr:Tracked Gd fs (decode P' V)
    · refine (Finset.card_le_card fun lam hlam ↦ ?_).trans (card_glue_bad_le
        (claimSum Φ (decode P' V)) σ (oodVal z (decode P' V)) y
        (fun k:Fin qs.length ↦ encAt P.κ P.R (joinMsg hκ (decode P' V)) qs[k])
        (fun k:Fin qs.length ↦ wordAt C qs[k]) ?_)
      · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hlam ⊢
        exact hlam.2
      · rcases hgood V hV htr with h | h | ⟨q,hq,hne⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hq
          exact Or.inr (Or.inr ⟨⟨k,hk⟩,hne⟩)
    · simp [htr]
  · rw [mul_comm]
    exact Nat.mul_le_mul_left _ (P'.card_iList_le Q')
open Classical in
theorem escRet_queryFrag_le_R (P P':LevelCode) {ℓ':ℕ} (hκ:P.κ=ℓ' + P'.κ) (per t c:ℕ)
    (hper:1≤per) (hpd:per * (P.κ + P.R)≤192)
    (h₀:List Ev) {wd:ℕ} {W:Word} (hW:(commits h₀)[c]? = some (P.κ + P.R,wd,W))
    {μ:ℕ} (Gd:Set (Column μ)) (fs:List E)
    (Q':(Fin ℓ'→Bool)→Fin P'.n→E) (C:Fin P.n→E) (Φ:List E→E) (σ:E)
    (z:List E) (y:E) (hviol:ViolR P Gd fs (fun _:Fin 0→Bool ↦ C) Φ σ)
    (hsep:OodSep P' Q' z) (J:List ℕ × E × List (List K)→List (ℕ × ℕ × Word)→Prop)
    (hJ : ∀ (qs:List ℕ) (lam:E),(∀ q∈qs,q < P.n)→qs.length=t →
      ViolR P' Gd fs Q' (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * y + 1 * lam * lam * ∑ k:Fin qs.length,lam ^ (k:ℕ) * wordAt C qs[k]) →
      J (qs,lam,qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFrag per (P.κ + P.R) t c) ≤
      eQuery P P' t:=by
  unfold escRet
  rw [retExp_commits (fun g cs ↦ if J g cs then 0 else 1),List.append_nil]
  obtain ⟨A,hA,hcatch⟩:=exists_agreeSet_R P P' hκ Gd fs Q' C Φ σ z y hviol hsep
  refine (retExp_queryFrag_le per (P.κ + P.R) t c hper hpd h₀ hW _
    (fun q ↦ ∀ h:q < P.n,(⟨q,h⟩:Fin P.n)∈A)
    ((((t + 1) * P'.listMax:ℕ):ENNReal) / Fintype.card E) ?_).trans ?_
  · intro qs hr hlen
    by_cases hall : ∀ q∈qs,∀ h:q < P.n,(⟨q,h⟩:Fin P.n)∈A
    · have:allIn (fun q ↦ ∀ h:q < P.n,(⟨q,h⟩:Fin P.n)∈A) qs=1:=by
        unfold allIn
        split_ifs with h
        · rfl
        · exact absurd hall h
      rw [this]
      exact (avg_le_one _ fun _ ↦ by split_ifs <;> simp).trans le_self_add
    · have hgood:QueryGoodR P P' hκ Gd fs Q' C Φ σ z y qs:=by
        by_contra hng; exact hall (hcatch qs hng)
      have hcard:=card_lambda_bad_le_R P P' hκ Gd fs Q' C Φ σ z y qs hr hgood
      refine le_trans ?_ le_add_self
      rw [avg_ite_le,ENNReal.div_eq_inv_mul]
      gcongr
      have hsub:=Finset.card_le_card (s:=univ.filter fun lam ↦ ¬ J (qs,lam,qs.map W)
          (commits h₀)) (t:=univ.filter fun lam:E ↦ ¬ ViolR P' Gd fs Q'
          (fun r ↦ Φ r + 1 * lam * eqEval z r +
            1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
          (σ + 1 * lam * y + 1 * lam * lam *
            ∑ k:Fin qs.length,lam ^ (k:ℕ) * wordAt C qs[k])) fun lam hlam ↦ by
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hlam ⊢
        exact fun hv ↦ hlam (hJ qs lam hr hlen hv)
      rw [← hlen]
      exact_mod_cast hsub.trans hcard
  · rw [card_filter_mem,eQuery]
    exact add_le_add (pow_frac_le P A hA t) le_rfl
open Classical in
theorem escRet_queryFragG_le_R (g:ℕ) (hg:g≤192) (P P':LevelCode) {ℓ':ℕ}
    (hκ:P.κ=ℓ' + P'.κ) (per t c:ℕ) (hper:1≤per) (hpd:per * (P.κ + P.R)≤192)
    (h₀:List Ev) {wd:ℕ} {W:Word} (hW:(commits h₀)[c]? = some (P.κ + P.R,wd,W))
    {μ:ℕ} (Gd:Set (Column μ)) (fs:List E)
    (Q':(Fin ℓ'→Bool)→Fin P'.n→E) (C:Fin P.n→E) (Φ:List E→E) (σ:E)
    (z:List E) (y:E) (hviol:ViolR P Gd fs (fun _:Fin 0→Bool ↦ C) Φ σ)
    (hsep:OodSep P' Q' z) (J:List ℕ × E × List (List K)→List (ℕ × ℕ × Word)→Prop)
    (hJ : ∀ (qs:List ℕ) (lam:E),(∀ q∈qs,q < P.n)→qs.length=t →
      ViolR P' Gd fs Q' (fun r ↦ Φ r + 1 * lam * eqEval z r +
          1 * lam * lam * Verifier.inducedWeight P.κ qs (powers lam qs.length) r)
        (σ + 1 * lam * y + 1 * lam * lam * ∑ k:Fin qs.length,lam ^ (k:ℕ) * wordAt C qs[k]) →
      J (qs,lam,qs.map W) (commits h₀)) :
    escRet (fun g h ↦ J g (commits h)) h₀ [] (queryFragG g per (P.κ + P.R) t c) ≤
      (2:ENNReal)⁻¹ ^ g * eQuery P P' t:=by
  refine escRet_powCheck_le g hg _ h₀ _ _ fun h hh ↦ ?_
  rw [← hh] at hW
  refine escRet_queryFrag_le_R P P' hκ per t c hper hpd h hW Gd fs Q' C Φ σ z y hviol hsep
    (fun g cs ↦ J g cs) fun qs lam hr hlen hv ↦ ?_
  rw [hh]
  exact hJ qs lam hr hlen hv
end
end LeanVM.Protocol.Whir.Sound
end
namespace LeanVM.Protocol.Whir.Sound
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  LeanVM.Protocol.Whir VerifierProgram Finset
section
section Combinators
variable {α:Type} {p:VerifierProgram α} {Pre:List Ev→Prop} {Post:α→List Ev→Prop}
  {εmax L T:ENNReal}
def specRetFact {R:α→Prop} (S:Spec p Pre Post εmax L T)
    (hR : ∀ {l:List Ev} {a:α},p.after l=some (.ret a)→R a) :
    Spec p Pre (fun a h ↦ R a∧Post a h) εmax L T :=
  { S with post:=fun hl ha hD ↦ ⟨hR ha,S.post hl ha hD⟩ }
open Classical in
noncomputable def specCases (c:Prop) (S₁:c→Spec p Pre Post εmax L T)
    (S₂ : ¬ c→Spec p Pre Post εmax L T):Spec p Pre Post εmax L T :=
  if hc:c then S₁ hc else S₂ hc
def specAnchor {Q:List Ev→α→List Ev→Prop}
    (S : ∀ h₁,Spec p (fun h ↦ h=h₁∧Pre h) (Q h₁) εmax L T) :
    Spec p Pre (fun a h ↦ ∃ h₁,h₁ <+: h∧Q h₁ a h) εmax L T where
  D h₀ l:=(S h₀).D h₀ l
  V h₀ l:=(S h₀).V h₀ l
  le_one h₀ l:=(S h₀).le_one h₀ l
  start_D h₀ hp:=(S h₀).start_D h₀ ⟨rfl,hp⟩
  start_V h₀ hp:=(S h₀).start_V h₀ ⟨rfl,hp⟩
  read {h₀ _ _} x hl ha hD:=(S h₀).read x hl ha hD
  grind {h₀ _ _ _} hl ha hD:=(S h₀).grind hl ha hD
  commit {h₀ _ _ _ _} word hl ha hw hD:=(S h₀).commit word hl ha hw hD
  sample {h₀ _ _} hl ha:=(S h₀).sample hl ha
  query {h₀ _ _ _ _ _} hl ha hq:=(S h₀).query hl ha hq
  moveEnd {h₀ _ _} hl ha hm hD:=(S h₀).moveEnd hl ha hm hD
  retEnd {h₀ _ _} hl ha hD:=(S h₀).retEnd hl ha hD
  retDoom {h₀ _ _} hl ha hD:=(S h₀).retDoom hl ha hD
  post {h₀ _ _} hl ha hD:=⟨h₀,List.prefix_append _ _,(S h₀).post hl ha hD⟩
  bound {h₀ _} hl hne hm hD:=(S h₀).bound hl hne hm hD
end Combinators
section Doom
variable (μ ℓ₀:ℕ) (w:List E→E) (i:ℕ) (P P':LevelCode) (ℓ ℓ' pre:ℕ)
  (Gd:Set (Column μ))
def MidCR (r:WhirStateT × List E) (cs:List (ℕ × ℕ × Word)):Prop :=
  ∃ cs₀ W',cs=cs₀ ++ [(P'.κ + P'.R,3 * 2 ^ ℓ',W')]∧WellShaped (3 * 2 ^ ℓ') W' ∧
    AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs₀
def OodCR (r:WhirStateT × List E) (z:List E) (cs:List (ℕ × ℕ × Word)):Prop :=
  MidCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r cs∧z.length=P.κ ∧
    OodSep P' (rowsOf ℓ' (laneO (i + 1) cs P'.n)) z
def GlueCR (r:WhirStateT × List E) (z:List E) (y:E) (hy:List E)
    (g:List ℕ × E × List (List K)) (cs:List (ℕ × ℕ × Word)):Prop :=
  (QuadOK hy y∧OodCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r z cs) ∧
    ViolR P' Gd r.1.folds (rowsOf ℓ' (laneO (i + 1) cs P'.n))
      (runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []))
      (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target
end Doom
section Lemmas
variable {μ ℓ₀:ℕ} {w:List E→E} {i:ℕ} {P P':LevelCode} {ℓ ℓ' pre:ℕ}
  {Gd:Set (Column μ)}
theorem afterFoldR_len {r:WhirStateT × List E} {cs:List (ℕ × ℕ × Word)}
    (h:AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs):r.1.folds.length=pre + ℓ:=by
  obtain ⟨⟨⟨hl,-⟩,-⟩,hr⟩:=h
  (clear * - r pre ℓ hr hl; omega)
theorem afterFoldR_κ {r:WhirStateT × List E} {cs:List (ℕ × ℕ × Word)}
    (h:AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs):μ - r.1.folds.length=P.κ:=by
  have:=afterFoldR_len h
  obtain ⟨⟨⟨-,-,hκ,-⟩,-⟩,-⟩:=h
  (clear * - μ r P ℓ pre this hκ; omega)
theorem glueMid_folds (r:WhirStateT × List E) (z:List E) (y:E) (hy:List E) (qs:List ℕ)
    (lam:E) (words:List (List K)) (hq:List E) :
    (glueMid μ i r z y hy qs lam words hq).folds=r.1.folds:=by
  rw [glueMid,glue_twoJ]
theorem midCR_of_commit {r:WhirStateT × List E} {cs:List (ℕ × ℕ × Word)} {W:Word}
    (next:Whir.Level) (hℓ':next.fold=ℓ') (hP':P'.κ + (pre + ℓ) + ℓ'=μ)
    (hR':P'.R=next.logInvRate) (h:AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs)
    (hW:WellShaped (3 * 2 ^ next.fold) W) :
    MidCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r
      (cs ++ [(μ - r.1.folds.length - next.fold + next.logInvRate,3 * 2 ^ next.fold,W)]):=by
  have hlen:=afterFoldR_len h
  subst hℓ'
  refine ⟨cs,W,?_,hW,h⟩
  congr 3
  (clear * - μ r next P' ℓ pre hR' hlen hP'; omega)
theorem midCR_word {r:WhirStateT × List E} {cs:List (ℕ × ℕ × Word)}
    (h:MidCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r cs) :
    ∃ cs₀,cs[i]? = some (P.κ + P.R,wdOf i ℓ,wordOf cs₀ i)∧wordOf cs i=wordOf cs₀ i ∧
      laneO i cs P.n=laneO i cs₀ P.n∧AfterFoldR μ ℓ₀ w i P ℓ pre Gd r cs₀:=by
  obtain ⟨cs₀,W',rfl,-,haf⟩:=h
  have hsh:=haf.1.2
  have hi:i < cs₀.length:=by rw [hsh.1]; (clear * - i; omega)
  exact ⟨cs₀,shapeOK_append hsh _,wordOf_append _ _ hi,laneO_append _ _ hi _,haf⟩
theorem levelPre_nextR (hP':P'.κ + (pre + ℓ) + ℓ'=μ) (r:WhirStateT × List E) (z:List E)
    (y:E) (hy:List E) (g:List ℕ × E × List (List K)) (hq:List E)
    (cs:List (ℕ × ℕ × Word)) (hglue:GlueCR μ ℓ₀ w i P P' ℓ ℓ' pre Gd r z y hy g cs)
    (hhq:QuadOK hq (enfOf i r.2 g.1 g.2.1 g.2.2)) :
    LevelPreR μ ℓ₀ w (i + 1) P' ℓ' (pre + ℓ)
      (gdNext P' ℓ' (i + 1) cs (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).folds Gd)
      (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) cs:=by
  obtain ⟨⟨hhy,⟨cs₀,W',rfl,hW',haf⟩,hz,-⟩,hviol⟩:=hglue
  have hlen:=afterFoldR_len haf
  have hκm:=afterFoldR_κ haf
  obtain ⟨⟨⟨-,-,-,hg,hquad,-⟩,hshape⟩,-⟩:=haf
  refine ⟨⟨?_,by simp,hP',?_,?_,?_⟩,?_⟩
  · rw [glueMid,glue_twoJ]; simp [hlen]
  · intro c hc
    rw [glueMid,glue_twoJ] at hc
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rw [glueMid,glue_twoJ]
    rcases hc with hc | rfl | rfl
    · exact hg c hc
    · refine ⟨le_rfl,?_⟩
      rw [hκm,← hz]
      exact isMultiaffine_eqEval z
    · exact ⟨le_rfl,isMultiaffine_inducedWeight _ _ _ (length_powers _ _)⟩
  · rw [glueMid,glue_twoJ]
    exact quadOK_zipWith (quadOK_zipWith hquad hhy _) hhq _
  · have hr:runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq) =
        runW w ℓ₀ (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []):=by
      rw [glueMid_runW,glueMid_runW]
    have ht:(glueMid μ i r z y hy g.1 g.2.1 g.2.2 hq).target =
        (glueMid μ i r z y hy g.1 g.2.1 g.2.2 []).target:=by
      rw [glueMid_target,glueMid_target]
    simp only [List.length_nil,Nat.sub_zero,foldsN,List.foldl_nil,hr,ht,glueMid_folds]
    intro V hV htr
    exact hviol V hV ((tracked_gdNext_iff P' ℓ' (i + 1) _ r.1.folds Gd hV).mp htr)
  · refine ⟨by simp [hshape.1],W',?_,?_⟩
    · rw [List.getElem?_append_right (by rw [hshape.1]),hshape.1,Nat.sub_self]
      simp [wdOf]
    · simpa [wdOf] using hW'
theorem postR_mid {ℓ₀ c₀ n₀:ℕ} {w:List E→E} {codes:ℕ→LevelCode} {pre:ℕ}
    {level next:Whir.Level} {rest:List Whir.Level} {fs:List E}
    (hfs:fs.length=pre + level.fold) {a:(WhirStateT × List E) × List E} {h:List Ev}
    (hpre:fs <+: a.1.1.folds)
    (hp:PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
      (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) fs Gd) a h) :
    PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h:=by
  have ht:a.1.1.folds.take (pre + level.fold)=fs:=by
    rw [← hfs]; exact (List.prefix_iff_eq_take.mp hpre).symm
  simp only [PostR,finInfo,gdFinal,ht]
  exact hp
end Lemmas
variable {μ ℓ₀ per c₀ n₀ g:ℕ} {w:List E→E} {codes:ℕ→LevelCode} {i:ℕ}
  {level next:Whir.Level} {rest:List Whir.Level} {pre:ℕ} {Gd:Set (Column μ)}
  {εmax T:ENNReal}
noncomputable def midQuerySpecR
    (H:MidHypJ μ ℓ₀ per c₀ n₀ w (codes i) (codes (i + 1)) level next pre) (hg:g≤192)
    (hQlt:eQuery (codes i) (codes (i + 1)) level.queries < 1)
    (K : ∀ s',Spec (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w (i + 1) (codes (i + 1)) next.fold (pre + level.fold)
        (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
          (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) a h)
      εmax εmax T)
    (r:WhirStateT × List E) (hr:r.1.folds.length=pre + level.fold) (z:List E) (y:E)
    (hy:List E) :
    Spec ((queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i)).bind fun gg ↦
          midFinishPJ μ per c₀ n₀ g i next rest r z y hy gg.1 gg.2.1 gg.2.2)
      (fun h ↦ QuadOK hy y∧OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd
        r z (viewC c₀ n₀ (commits h)))
      (fun a h ↦ r.1.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h)
      εmax ((2:ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries) T :=
  ((Spec.ofNoMove (p:=queryFragG g per (μ - r.1.folds.length + level.logInvRate) level.queries
        (cidx c₀ n₀ i))
      (Pre:=fun h ↦ QuadOK hy y∧OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold
        pre Gd r z (viewC c₀ n₀ (commits h)))
      (Post:=fun gg h ↦ GlueCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd
        r z y hy gg (viewC c₀ n₀ (commits h)))
      (εmax:=εmax) (T:=0) (noMoves_queryFragG _ _ _ _ _).noMove
      ((grind_disc_le g _).trans_lt hQlt) fun h₀ hp ↦ by
        obtain ⟨cs₀,hW,-,-,haf⟩:=midCR_word hp.2.1
        have hκm:=afterFoldR_κ haf
        have hd:μ - r.1.folds.length + level.logInvRate=(codes i).κ + (codes i).R:=by
          rw [hκm,H.hR]
        have hκ':(codes i).κ=next.fold + (codes (i + 1)).κ:=by
          have:=H.hP; have:=H.hP'; omega
        have hlf:r.2.length=level.fold:=haf.2
        have hviol:ViolR (codes i) Gd r.1.folds
            (fun _:Fin 0→Bool ↦ fun v ↦ foldsN r.2 (laneO i cs₀ (codes i).n) 0 v)
            (runW w ℓ₀ r.1) r.1.target:=by
          have:=haf.1.1.2.2.2.2.2
          rwa [hlf,Nat.sub_self,rowsOf_zero] at this
        have hW':=commits_cidx H.hc hW
        rw [hd]
        refine escRet_queryFragG_le_R g hg (codes i) (codes (i + 1)) hκ' per level.queries
          (cidx c₀ n₀ i) H.hper H.hpd h₀ hW' Gd r.1.folds
          (rowsOf next.fold (laneO (i + 1) (viewC c₀ n₀ (commits h₀)) (codes (i + 1)).n)) _
          (runW w ℓ₀ r.1) r.1.target z y hviol hp.2.2.2
          (fun gg cs ↦ GlueCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z y
            hy gg (viewC c₀ n₀ cs))
          fun qs lam hr' hlen hv ↦ ⟨hp,?_⟩
        rw [glueMid_runW,glueMid_target,enfOf_eq haf.1.2 r.2 hlf qs hr' lam,hκm]
        exact hv).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun gg ↦
    (roundPolyInv (fun cs ↦ GlueCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd
        r z y hy gg (viewC c₀ n₀ cs)) (enfOf i r.2 gg.1 gg.2.1 gg.2.2) (T:=εmax) le_rfl).bind'
      fun hq ↦
      (K (glueMid μ i r z y hy gg.1 gg.2.1 gg.2.2 hq)).mono
        (fun h hp ↦ levelPre_nextR H.hP' r z y hy gg hq _ hp.2 hp.1)
        (fun a h hp ↦ by
          rw [glueMid_folds] at hp
          exact ⟨hp.1,postR_mid hr hp.1 hp.2⟩)
        le_rfl le_rfl le_rfl
noncomputable def midTailSpecR
    (H:MidHypJ μ ℓ₀ per c₀ n₀ w (codes i) (codes (i + 1)) level next pre) (hg:g≤192)
    (hεO:eOod (codes (i + 1)) (codes i).κ≤εmax) (hOlt:eOod (codes (i + 1)) (codes i).κ < 1)
    (hQlt:eQuery (codes i) (codes (i + 1)) level.queries < 1)
    (hεQ:(2:ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries≤εmax)
    (K : ∀ s',Spec (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w (i + 1) (codes (i + 1)) next.fold (pre + level.fold)
        (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
          (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) a h)
      εmax εmax T)
    (r:WhirStateT × List E) (hr:r.1.folds.length=pre + level.fold) :
    Spec (midTailPJ μ per c₀ n₀ g i level next rest r)
      (fun h ↦ AfterFoldR μ ℓ₀ w i (codes i) level.fold pre Gd r (viewC c₀ n₀ (commits h)))
      (fun a h ↦ r.1.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h) εmax 0 T :=
  (commitInv (fun cs ↦ AfterFoldR μ ℓ₀ w i (codes i) level.fold pre Gd r (viewC c₀ n₀ cs))
      (fun cs ↦ MidCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r
        (viewC c₀ n₀ cs))
      (μ - r.1.folds.length - next.fold + next.logInvRate) (3 * 2 ^ next.fold)
      (fun cs W h hW ↦ by
        rw [viewC_append (le_length_of_viewC (ne_nil_of_shapeOK h.1.2))]
        exact midCR_of_commit next rfl H.hP' H.hR' h hW)
      (T:=eOod (codes (i + 1)) (codes i).κ) hεO).bind' fun _ ↦
  ((Spec.ofNoMove (p:=sampleChallenges (μ - r.1.folds.length))
      (Pre:=fun h ↦ MidCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r
        (viewC c₀ n₀ (commits h)))
      (Post:=fun z h ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
        (viewC c₀ n₀ (commits h)))
      (εmax:=εmax) (T:=0) (noMoves_sampleN _).noMove hOlt fun h₀ hp ↦ by
        obtain ⟨cs₀,-,-,-,haf⟩:=midCR_word hp
        have hκm:=afterFoldR_κ haf
        have hκ:μ - r.1.folds.length=next.fold + (codes (i + 1)).κ:=by
          rw [hκm]; have:=H.hP; have:=H.hP'; omega
        have hκ1:1≤μ - r.1.folds.length:=by rw [hκm]; exact (codes i).hκ
        refine (escRet_sampleN_le (codes (i + 1)) hκ hκ1
          (rowsOf next.fold (laneO (i + 1) (viewC c₀ n₀ (commits h₀)) (codes (i + 1)).n))
          (fun z cs ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
            (viewC c₀ n₀ cs)) h₀
          fun z hz hsep ↦ ⟨hp,hz.trans hκm,hsep⟩).trans (by rw [hκm])).mono
      (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl).bind' fun z ↦
  (readInv (fun cs ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
      (viewC c₀ n₀ cs)) (T:=0) zero_le).bind' fun y ↦
  (roundPolyInv (fun cs ↦ OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold next.fold pre Gd r z
      (viewC c₀ n₀ cs)) y
      (T:=(2:ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries) hεQ).bind'
    fun hy ↦
  (grindPreInv (fun cs ↦ QuadOK hy y∧OodCR μ ℓ₀ w i (codes i) (codes (i + 1)) level.fold
      next.fold pre Gd r z (viewC c₀ n₀ cs)) g hεQ).bind' fun _ ↦
  (midQuerySpecR H hg hQlt K r hr z y hy).congr
    (query_bindG' per g (cidx c₀ n₀ i) (μ - r.1.folds.length + level.logInvRate) level.queries
      fun qs lam words ↦ midFinishPJ μ per c₀ n₀ g i next rest r z y hy qs lam words).symm
noncomputable def midSpecR
    (H:MidHypJ μ ℓ₀ per c₀ n₀ w (codes i) (codes (i + 1)) level next pre) (hg:g≤192)
    (hεF:eFold (codes i) level.fold≤εmax) (hεO:eOod (codes (i + 1)) (codes i).κ≤εmax)
    (hOlt:eOod (codes (i + 1)) (codes i).κ < 1)
    (hQlt:eQuery (codes i) (codes (i + 1)) level.queries < 1)
    (hεQ:(2:ENNReal)⁻¹ ^ g * eQuery (codes i) (codes (i + 1)) level.queries≤εmax)
    (K : ∀ s',Spec (whirPrefixJ μ per c₀ n₀ g (i + 1) (next :: rest) s')
      (fun h ↦ LevelPreR μ ℓ₀ w (i + 1) (codes (i + 1)) next.fold (pre + level.fold)
        (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) s'
        (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s'.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ (i + 1) (pre + level.fold) (next :: rest)
          (gdNext (codes (i + 1)) next.fold (i + 1) (viewC c₀ n₀ (commits h)) s'.folds Gd) a h)
      εmax εmax T)
    (s:WhirStateT) :
    Spec (whirPrefixJ μ per c₀ n₀ g i (level :: next :: rest) s)
      (fun h ↦ LevelPreR μ ℓ₀ w i (codes i) level.fold pre Gd s (viewC c₀ n₀ (commits h)))
      (fun a h ↦ s.folds <+: a.1.1.folds ∧
        PostR μ ℓ₀ w codes c₀ n₀ i pre (level :: next :: rest) Gd a h) εmax εmax T :=
  (((specRetFact (R:=fun r ↦ s.folds <+: r.1.folds)
      (foldRoundsSpecR μ ℓ₀ w i (codes i) level.fold pre Gd (viewC c₀ n₀)
        (fun cs ↦ ShapeOK i (codes i) level.fold (viewC c₀ n₀ cs)) H.hw H.hℓ₀ hεF level.fold s [])
      fun ha ↦ foldRoundsT_folds_prefix _ _ _ ha).bind' fun r ↦
    specCases (s.folds <+: r.1.folds∧r.1.folds.length=pre + level.fold)
      (fun hr ↦ (midTailSpecR H hg hεO hOlt hQlt hεQ K r hr.2).mono (fun _ hp ↦ hp.2)
        (fun _ _ hp ↦ ⟨hr.1.trans hp.1,hp.2⟩) le_rfl le_rfl le_rfl)
      (fun hr ↦ Spec.dead.mono (fun _ hp ↦ hr ⟨hp.1,afterFoldR_len hp.2⟩) (fun _ _ h ↦ h)
        le_rfl le_rfl le_rfl)).mono
    (fun _ hp ↦ ⟨⟨hp.1,hp.2⟩,by simp⟩) (fun _ _ h ↦ h) le_rfl hεF le_rfl).congr
    (whirPrefixJ_mid μ per c₀ n₀ g i level next rest s).symm
end
end LeanVM.Protocol.Whir.Sound
end
