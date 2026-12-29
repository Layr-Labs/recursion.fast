import ProjectedSupport
import ProjectedCode
import ProjectedScalar

-- ProjectedDescent.lean
section
namespace ProjectedMatrix.Puncture
open Finset
open scoped Classical
noncomputable section
variable {F:Type} [Field F] {n b k A L:ℕ}
abbrev Group (F:Type) (b n:ℕ):=Rows F (Fin b) (Fin n)
abbrev Stack (F:Type) (b n:ℕ):=Group F b n × Group F b n
def stack (M:Stack F b n):Group F (b+b) n:=Fin.append M.1 M.2
omit [Field F] in
theorem stack_inj:Function.Injective (stack (F:=F) (n:=n) (b:=b)):=by
  intro M N e
  exact Prod.ext (funext fun i => by simpa only [stack,Fin.append_left,Fin.append_right] using congrFun e (Fin.castAdd b i))
    (funext fun i => by simpa only [stack,Fin.append_left,Fin.append_right] using congrFun e (Fin.natAdd b i))
def joint (Ω:Finset (Fin n)) (Y M:Stack F b n) :=
  agree Ω Y.1 M.1∩agree Ω Y.2 M.2
omit [Field F] in
theorem stack_agree (Ω:Finset (Fin n)) (Y M:Stack F b n) :
    joint Ω Y M=agree Ω (stack Y) (stack M):=by
  ext j
  simp only [joint,agree,mem_inter,mem_filter]
  constructor
  · rintro ⟨⟨hj,h⟩,_,h'⟩
    exact ⟨hj,Fin.addCases (fun i => by simpa only [stack,Fin.append_left,Fin.append_right] using h i)
      (fun i => by simpa only [stack,Fin.append_left,Fin.append_right] using h' i)⟩
  · rintro ⟨hj,h⟩
    exact ⟨⟨hj,fun i => by simpa only [stack,Fin.append_left,Fin.append_right] using h (Fin.castAdd b i)⟩,
      hj,fun i => by simpa only [stack,Fin.append_left,Fin.append_right] using h (Fin.natAdd b i)⟩
variable [Fintype F]
def parents (C:Code F (Fin n)) (Ω:Finset (Fin n)) (A:ℕ) (Y:Stack F b n) :
    Finset (Stack F b n) :=
  univ.filter fun M => (∀ i,M.1 i∈C)∧(∀ i,M.2 i∈C)∧A≤(joint Ω Y M).card
theorem parent_count {C:Code F (Fin n)} (hL:listBound C A L)
    (hq:(L+1)*(L+1) < Fintype.card F)
    (Ω:Finset (Fin n)) (Y:Stack F b n):(parents C Ω A Y).card≤L:=by
  by_contra! h
  obtain ⟨f⟩:=Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (L+1))≤Fintype.card ↥(parents C Ω A Y) by simpa using h)
  let W:=fun i => stack (f i).val
  obtain ⟨z,hz⟩:=Lvm6.ProjectedCode.preserve hq W
    (stack_inj.comp (Subtype.val_injective.comp f.injective))
  have sub:univ.image (fun i => Lvm6.ProjectedCode.mix (W i) z) ⊆ near C A (combine z (stack Y)):=by
    intro u hu
    obtain ⟨i,_,rfl⟩:=mem_image.mp hu
    obtain ⟨ha,hb,hc⟩:=(mem_filter.mp (f i).property).2
    change combine z (W i)∈_
    simp only [near,mem_filter,mem_univ,true_and]
    refine ⟨combine_mem z ?_,hc.trans (card_le_card ?_)⟩
    · exact Fin.addCases (fun l => by simpa only [W,stack,Fin.append_left,Fin.append_right] using ha l)
        (fun l => by simpa only [W,stack,Fin.append_left,Fin.append_right] using hb l)
    · rw [stack_agree]
      intro j hj
      simp only [agree,mem_filter] at hj
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [combine_at,combine_at]
      exact sum_congr rfl fun l _ => congrArg (z l * ·) (hj.2 l)
  have hn:=(card_le_card sub).trans (hL _)
  rw [card_image_of_injective _ hz,card_univ,Fintype.card_fin] at hn
  omega
def score (a m:Group F b k):F := ∑ j,rowSum (fun i => a i j) (fun i => m i j)
def total (a:Stack F b k) (M:Stack F b k):F:=score a.1 M.1 + score a.2 M.2
def unpackRows (D:(Fin n→F) →ₗ[F] (Fin k→F)) (U:Group F b n):Group F b k :=
  fun i => D (U i)
def unpackStack (D:(Fin n→F) →ₗ[F] (Fin k→F)) (M:Stack F b n):Stack F b k :=
  (unpackRows D M.1,unpackRows D M.2)
omit [Fintype F] in
theorem unpack_mix (D:(Fin n→F) →ₗ[F] (Fin k→F)) (M:Stack F b n)
    (P:Fin b→Fin b→F) :
    unpackRows D (mix M.1 M.2 P)=mix (unpackStack D M).1 (unpackStack D M).2 P:=by
  funext i
  simp only [mix,unpackStack,unpackRows,combine,map_sum,map_add,map_smul]
section SparseFold
variable [CharP F 2]
def shearWeights (hb:4≤b) (a:Stack F b k) (R:ShearMatrix b F) (x:F):Group F b k :=
  fun i j => a.1 i j + x * (a.2 i j + adj (shearP hb R 0) (fun t => a.1 t j) i)
def shearMsg (hb:4≤b) (a M:Stack F b k) (R:ShearMatrix b F):Fin 3→F :=
  let u:=mix M.1 M.2 (shearP hb R 0)
  let v:=fun i j => a.2 i j + adj (shearP hb R 0) (fun t => a.1 t j) i
  ![score a.1 u,score v u + score a.1 M.2,total a M + score a.1 u]
def wireShear (σ g₀ g₁:F):Fin 3→F := ![g₀,g₁,σ+g₀]
def evalShear (g:Fin 3→F) (x:F):=g 0 + x * (g 1 + x*g 2)
omit [Fintype F] [CharP F 2] in
theorem sparse_action (hb:4≤b) (R:ShearMatrix b F) (x:F) (v:Fin b→F) (i:Fin b) :
    act (shearP hb R x) v i=act (shearP hb R 0) v i + x * v i:=by
  simp [act,shearP,add_mul,ite_mul,sum_add_distrib]
omit [Fintype F] in
theorem shear_score (hb:4≤b) (a M:Stack F b k) (R:ShearMatrix b F) (x:F) :
    score (shearWeights hb a R x) (mix M.1 M.2 (shearP hb R x)) =
      evalShear (shearMsg hb a M R) x:=by
  let u:=mix M.1 M.2 (shearP hb R 0)
  let v:=fun i j => a.2 i j + adj (shearP hb R 0) (fun t => a.1 t j) i
  change _=score a.1 u + x * (score v u + score a.1 M.2 + x * (total a M + score a.1 u))
  simp only [u,v,score,shearWeights,total,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [mix_at,sparse_action hb R x,← add_assoc]
  exact shear_check (fun i => a.1 i j) (fun i => a.2 i j)
    (fun i => M.1 i j) (fun i => M.2 i j) (shearP hb R 0) x
def shearForgery (hb:4≤b) (D:(Fin n→F) →ₗ[F] (Fin k→F))
    (a:Stack F b k) (R:ShearMatrix b F) (g:Fin 3→F)
    (s:Finset (Stack F b n)):Finset F :=
  s.biUnion fun M =>
    let c:=shearMsg hb a (unpackStack D M) R
    if g=c then ∅ else univ.filter fun x => evalShear g x=evalShear c x
omit [CharP F 2] in
theorem shear_forgery_bound (hb:4≤b) (D:(Fin n→F) →ₗ[F] (Fin k→F))
    (a:Stack F b k) (R:ShearMatrix b F) (g:Fin 3→F)
    {s:Finset (Stack F b n)} (hs:s.card≤L) :
    (shearForgery hb D a R g s).card≤L * 2:=by
  refine le_trans (card_biUnion_le_card_mul s _ 2 ?_) (Nat.mul_le_mul_right 2 hs)
  intro M _
  dsimp only
  split
  · simp
  · exact LeanVM.Protocol.Whir.card_quadratic_eq_le _ _ (by assumption)
omit [Fintype F] [CharP F 2] in
theorem shear_inherits {hb:4≤b} {a M:Stack F b k} {R:ShearMatrix b F} {σ g₀ g₁:F}
    (h:wireShear σ g₀ g₁=shearMsg hb a M R):σ=total a M:=by
  have e₀:=congrFun h 0
  have e₂:=congrFun h 2
  simp only [wireShear,shearMsg,Matrix.cons_val_zero,Matrix.cons_val_two] at e₀ e₂
  exact add_right_cancel ((congrArg (σ + ·) e₀.symm).trans e₂)
theorem reverse_shear {hb:4≤b} {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {Y:Stack F b n} {D:(Fin n→F) →ₗ[F] (Fin k→F)}
    {a:Stack F b k} {R:ShearMatrix b F} {σ g₀ g₁ x:F}
    (hR:R∉shearFailures hb C Ω A Y.1 Y.2)
    (hx:x∉shearForgery hb D a R (wireShear σ g₀ g₁) (parents C Ω A Y))
    {W:Group F b n} (hW : ∀ i,W i∈C)
    (ha:A≤(agree Ω (mix Y.1 Y.2 (shearP hb R x)) W).card)
    (hc:score (shearWeights hb a R x) (unpackRows D W)=evalShear (wireShear σ g₀ g₁) x) :
    ∃ M∈parents C Ω A Y,mix M.1 M.2 (shearP hb R x)=W ∧
      joint Ω Y M=agree Ω (mix Y.1 Y.2 (shearP hb R x)) W ∧
      wireShear σ g₀ g₁=shearMsg hb a (unpackStack D M) R∧σ=total a (unpackStack D M):=by
  obtain ⟨u,v,hu,hv,hm,he⟩:=shear_lift x hR hW ha
  let M:=(u,v)
  have hj:joint Ω Y M=agree Ω (mix Y.1 Y.2 (shearP hb R x)) W:=by
    rw [← he]
    ext j
    simp only [joint,M,mem_inter]
  have hp:M∈parents C Ω A Y :=
    mem_filter.mpr ⟨mem_univ _,hu,hv,by rw [hj]; exact ha⟩
  have eq:wireShear σ g₀ g₁=shearMsg hb a (unpackStack D M) R:=by
    by_contra ne
    apply hx
    refine mem_biUnion.mpr ⟨M,hp,?_⟩
    dsimp only
    rw [ite_eq_right ne]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← hc,← shear_score,← unpack_mix,show mix M.1 M.2 (shearP hb R x)=W from hm]
  exact ⟨M,hp,hm,hj,eq,shear_inherits eq⟩
end SparseFold
section TraceFold
variable [CharP F 2]
abbrev Coeff (F:Type):=F × F × F × F × F
def traceEval (g:Coeff F):=discrepancy g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
def traceWeights (a:Stack F 2 k) (p:Triple F):Group F 2 k :=
  fun i j => a.1 i j + adj (traceP p) (fun t => a.2 t j) i
def dot (a b:Fin k→F) := ∑ j,a j * b j
def traceMsg (a M:Stack F 2 k):Coeff F :=
  (total a M,
   (dot (a.1 0) (M.2 0) + dot (a.2 1) (M.1 1)) +
    (dot (a.1 1) (M.2 1) + dot (a.2 0) (M.1 0)),
   dot (a.1 0) (M.2 1) + dot (a.2 0) (M.1 1),
   dot (a.1 1) (M.2 0) + dot (a.2 1) (M.1 0),
   dot (a.2 0) (M.2 0) + dot (a.2 1) (M.2 1))
omit [Fintype F] in
theorem trace_score (a M:Stack F 2 k) (p:Triple F) :
    score (traceWeights a p) (mix M.1 M.2 (traceP p))=traceEval (traceMsg a M) p:=by
  simp only [score,traceWeights,traceEval,traceMsg,total,dot,discrepancy,
    mul_sum,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [rowSum,adj,mix_at,act,Fin.sum_univ_two,traceP,Matrix.cons_val_zero,Matrix.cons_val_one]
  convert trace_check (a.1 0 j) (a.2 0 j) (a.1 1 j) (a.2 1 j)
    (M.1 0 j) (M.2 0 j) (M.1 1 j) (M.2 1 j) p.1 p.2.1 p.2.2 using 1 <;>
      ring
omit [CharP F 2] in
theorem trace_collision (g c:Coeff F) (hne:g≠c) :
    (univ.filter fun p => traceEval g p=traceEval c p).card≤Fintype.card F ^ 2 * 2:=by
  let a:=g.2.1 - c.2.1
  let b:=g.2.2.1 - c.2.2.1
  let d:=g.2.2.2.2 - c.2.2.2.2
  let e:=g.2.2.2.1 - c.2.2.2.1
  have h:a=0→b=0→e=0→d=0→g.1 - c.1≠0:=by
    intro ha hb he hd h₀
    exact hne (Prod.ext (sub_eq_zero.mp h₀) (Prod.ext (sub_eq_zero.mp ha)
      (Prod.ext (sub_eq_zero.mp hb) (Prod.ext (sub_eq_zero.mp he) (sub_eq_zero.mp hd)))))
  refine le_trans (card_le_card ?_) (trace_distinct (g.1 - c.1) a b e d h)
  intro p hp
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  refine Eq.trans ?_ (sub_eq_zero.mpr (mem_filter.mp hp).2)
  simp only [traceEval,discrepancy,a,b,d,e]
  ring
def traceForgery (D:(Fin n→F) →ₗ[F] (Fin k→F)) (a:Stack F 2 k)
    (g:Coeff F) (s:Finset (Stack F 2 n)):Finset (Triple F) :=
  s.biUnion fun M =>
    let c:=traceMsg a (unpackStack D M)
    if g=c then ∅ else univ.filter fun p => traceEval g p=traceEval c p
omit [CharP F 2] in
theorem trace_forgery_bound (D:(Fin n→F) →ₗ[F] (Fin k→F))
    (a:Stack F 2 k) (g:Coeff F) {s:Finset (Stack F 2 n)} (hs:s.card≤L) :
    (traceForgery D a g s).card≤L * (Fintype.card F ^ 2 * 2):=by
  refine le_trans (card_biUnion_le_card_mul s _ _ ?_) (Nat.mul_le_mul_right _ hs)
  intro M _
  dsimp only
  split
  · simp
  · exact trace_collision _ _ (by assumption)
theorem reverse_trace {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {Y:Stack F 2 n} {D:(Fin n→F) →ₗ[F] (Fin k→F)}
    {a:Stack F 2 k} {g:Coeff F} {p:Triple F}
    (h:p∉traceFailures C Ω A Y.1 Y.2∪traceForgery D a g (parents C Ω A Y))
    {W:Group F 2 n} (hW : ∀ i,W i∈C)
    (ha:A≤(agree Ω (mix Y.1 Y.2 (traceP p)) W).card)
    (hc:score (traceWeights a p) (unpackRows D W)=traceEval g p) :
    ∃ M∈parents C Ω A Y,mix M.1 M.2 (traceP p)=W ∧
      joint Ω Y M=agree Ω (mix Y.1 Y.2 (traceP p)) W ∧
      g=traceMsg a (unpackStack D M)∧g.1=total a (unpackStack D M):=by
  obtain ⟨u,v,hu,hv,hm,he⟩:=trace_lift (p:=p) (fun hp => h (mem_union_left _ hp)) hW ha
  let M:=(u,v)
  have hj:joint Ω Y M=agree Ω (mix Y.1 Y.2 (traceP p)) W:=by
    rw [← he]
    ext j
    simp only [joint,M,mem_inter]
  have hp:M∈parents C Ω A Y :=
    mem_filter.mpr ⟨mem_univ _,hu,hv,by rw [hj]; exact ha⟩
  have eq:g=traceMsg a (unpackStack D M):=by
    by_contra ne
    apply h
    refine mem_union_right _ (mem_biUnion.mpr ⟨M,hp,?_⟩)
    dsimp only
    rw [ite_eq_right ne]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← hc,← trace_score,← unpack_mix,show mix M.1 M.2 (traceP p)=W from hm]
  exact ⟨M,hp,hm,hj,eq,congrArg Prod.fst eq⟩
end TraceFold
end
end ProjectedMatrix.Puncture
end

-- ProjectedStage.lean
section
namespace ProjectedMatrix.Puncture
open Finset Lvm6.ProjectedLedger
open ProjectedScalar (fraction)
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [Fintype F] {b k n A p:ℕ}
def halves (U:Group F (b*2) n):Stack F b n :=
  (fun i => U (finProdFinEquiv (i,0)),fun i => U (finProdFinEquiv (i,1)))
def merge (M:Stack F b n):Group F (b*2) n :=
  fun i => let j:=finProdFinEquiv.symm i
           if j.2=0 then M.1 j.1 else M.2 j.1
omit [Field F] [Fintype F] in
theorem halves_merge (M:Stack F b n):halves (merge M)=M:=by
  simp [halves,merge]
omit [Field F] [Fintype F] in
theorem merge_halves (Y:Group F (b*2) n):merge (halves Y)=Y:=by
  funext i
  obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective i
  fin_cases j <;> simp [merge,halves]
theorem coord {H I K:Type} [Fintype I] (Ω:Finset K) (Y V:Rows H I K) (j:K) :
    j∈agree Ω Y V↔j∈Ω ∧ ∀ i,V i j=Y i j:=by
  exact mem_filter
omit [Field F] [Fintype F] in
theorem joint_halves (Ω:Finset (Fin n)) (Y W:Group F (b*2) n) :
    joint Ω (halves Y) (halves W)=agree Ω Y W:=by
  ext j
  rw [joint,mem_inter]
  rw [coord,coord,coord]
  simp only [halves]
  constructor
  · rintro ⟨⟨hj,h⟩,_,h'⟩
    refine ⟨hj,?_⟩
    intro i
    obtain ⟨⟨i,l⟩,rfl⟩:=finProdFinEquiv.surjective i
    fin_cases l
    · exact h i
    · exact h' i
  · rintro ⟨hj,h⟩
    exact ⟨⟨hj,fun _ => h _⟩,hj,fun _ => h _⟩
omit [Fintype F] in
theorem score_halves (a U:Group F (b*2) k) :
    score a U=total (halves a) (halves U):=by
  simp only [total,score,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold rowSum
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=b) (n:=2)),Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two,sum_add_distrib,halves]
omit [Fintype F] in
theorem unmerge (D:(Fin n→F) →ₗ[F] (Fin k→F)) (M:Stack F b n) :
    halves (unpackRows D (merge M))=unpackStack D M:=by
  have h (U:Group F (b*2) n) :
      halves (unpackRows D U)=unpackStack D (halves U):=rfl
  rw [h,halves_merge]
structure State (F:Type) (b k n:ℕ) where
  Y:Group F b n
  a:Group F b k
  σ:F
def valid (C:Code F (Fin n)) (Ω:Finset (Fin n)) (A:ℕ)
    (D:(Fin n→F) →ₗ[F] (Fin k→F)) (S:State F b k n) (W:Group F b n) :=
  (∀ i,W i∈C)∧A≤(agree Ω S.Y W).card∧score S.a (unpackRows D W)=S.σ
def projectRows (P:Fin b→Fin b→F) (W:Group F (b*2) n) :=
  mix (halves W).1 (halves W).2 P
def pulls (C:Code F (Fin n)) (Ω:Finset (Fin n)) (A:ℕ)
    (D:(Fin n→F) →ₗ[F] (Fin k→F)) {d:ℕ} (S:State F b k n)
    (T:State F d k n) (fold:Group F b n→Group F d n):Prop :=
  ∀ W,valid C Ω A D T W → ∃ V,valid C Ω A D S V∧fold V=W∧agree Ω S.Y V=agree Ω T.Y W
omit [Fintype F] in
theorem pulls_trans {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {D:(Fin n→F) →ₗ[F] (Fin k→F)} {d e:ℕ}
    {S:State F b k n} {T:State F d k n} {Z:State F e k n}
    {f:Group F b n→Group F d n} {g:Group F d n→Group F e n}
    (h:pulls C Ω A D S T f) (h':pulls C Ω A D T Z g):pulls C Ω A D S Z (g ∘ f):=by
  intro W hw
  obtain ⟨U,hu,rfl,he⟩:=h' _ hw
  obtain ⟨V,hv,rfl,he'⟩:=h _ hu
  exact ⟨V,hv,rfl,he'.trans he⟩
def pullsLoss (C:Code F (Fin n)) (Ω:Finset (Fin n)) (A loss:ℕ)
    (D:(Fin n→F) →ₗ[F] (Fin k→F)) {d:ℕ} (S:State F b k n)
    (T:State F d k n) (fold:Group F b n→Group F d n):Prop :=
  ∀ W,valid C Ω (A + loss) D T W →
    ∃ V,valid C Ω A D S V ∧ fold V=W ∧
      agree Ω S.Y V ⊆ agree Ω T.Y W ∧ (agree Ω T.Y W \ agree Ω S.Y V).card≤loss
omit [Fintype F] in
theorem pullsLoss_trans {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {D:(Fin n→F) →ₗ[F] (Fin k→F)} {d e l₁ l₂:ℕ}
    {S:State F b k n} {T:State F d k n} {Z:State F e k n}
    {f:Group F b n→Group F d n} {g:Group F d n→Group F e n}
    (h:pullsLoss C Ω A l₁ D S T f) (h':pullsLoss C Ω (A + l₁) l₂ D T Z g) :
    pullsLoss C Ω A (l₁ + l₂) D S Z (g ∘ f):=by
  intro W hw
  rw [← Nat.add_assoc] at hw
  obtain ⟨U,hu,rfl,hs',hl'⟩:=h' _ hw
  obtain ⟨V,hv,rfl,hs,hl⟩:=h _ hu
  refine ⟨V,hv,rfl,hs.trans hs',?_⟩
  have hsub:agree Ω Z.Y (g (f V)) \ agree Ω S.Y V ⊆
      (agree Ω Z.Y (g (f V)) \ agree Ω T.Y (f V)) ∪ (agree Ω T.Y (f V) \ agree Ω S.Y V):=by
    intro j hj
    simp only [mem_sdiff,mem_union] at hj ⊢
    by_cases hmem:j∈agree Ω T.Y (f V)
    · exact Or.inr ⟨hmem,hj.2⟩
    · exact Or.inl ⟨hj.1,hmem⟩
  have hc:=(card_le_card hsub).trans (card_union_le _ _)
  omega
theorem parent_valid {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {D:(Fin n→F) →ₗ[F] (Fin k→F)} {S:State F (b*2) k n} {M:Stack F b n}
    (hp:M∈parents C Ω A (halves S.Y))
    (he:S.σ=total (halves S.a) (unpackStack D M)) :
    valid C Ω A D S (merge M):=by
  obtain ⟨hu,hv,hc⟩:=(mem_filter.mp hp).2
  constructor
  · intro i
    unfold merge
    dsimp only
    split
    · exact hu _
    · exact hv _
  · rw [← joint_halves,halves_merge,score_halves,unmerge]
    exact ⟨hc,he.symm⟩
end
end ProjectedMatrix.Puncture
end
