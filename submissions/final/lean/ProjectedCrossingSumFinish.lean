import QuadECExpansion
import ProjectedCrossingsCheck

-- ProjectedCrossingSumFee.lean
section
/- Adapted from the low-rank estimates in profile 111680622. -/


section SourceProjectedCrossingSumBasis
namespace Lvm6.ProjectedCode.Width25.Low.Cross
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat} {p:Fin k→Nat}
abbrev Matrix (H:Type) (k:Nat):=Fin k→Fin k→H
def unitRow (H:Type) [Field H] (i:Fin k):Fin k→H :=
  fun j => if i=j then 1 else 0
def combine (v:Fin k→Scalar H):(Fin k→H) →ₗ[H] Scalar H :=
  ∑ i,(LinearMap.proj i).smulRight (v i)
theorem combine_eq (v:Fin k→Scalar H) (b:Fin k→H) :
    combine v b = ∑ i,b i • v i:=by
  simp [combine,LinearMap.sum_apply]
theorem unit_eq (v:Fin k→Scalar H) (i:Fin k) :
    combine v (unitRow H i)=v i:=by
  simp [combine_eq,unitRow,ite_smul]
def coords (a:Coeff H p) (i:Fin k):Finset (Fin k→H) :=
  insert (unitRow H i) (univ.image fun n => ∑ j,a i n j • unitRow H (j.castLE i.isLt))
theorem coords_card (a:Coeff H p) (hp : ∀ i,0 < p i) (i:Fin k) :
    (coords a i).card≤p i:=by
  unfold coords
  refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le 1).trans ?_)
  rw [card_univ,Fintype.card_fin,Nat.sub_add_cancel (hp i)]
theorem coords_image (a:Coeff H p) (v:Fin k→Scalar H) (i:Fin k) :
    (coords a i).image (combine v)=decode v a i:=by
  simp [coords,decode,image_image,Function.comp_def,unit_eq]
theorem coords_zero (a:Coeff H p) {i j:Fin k} (h:i < j)
    {b:Fin k→H} (hb:b∈coords a i):b j=0:=by
  rw [coords,mem_insert,mem_image] at hb
  rcases hb with rfl|⟨n,_,rfl⟩
  · exact ite_eq_right (ne_of_lt h)
  · rw [Finset.sum_apply (M:=fun _:Fin k => H)]
    apply sum_eq_zero
    intro t _
    have hn:t.castLE i.isLt≠j:=by
      intro he
      have:=congrArg Fin.val he
      simp only [Fin.val_castLE] at this
      lia
    rw [Pi.smul_apply,unitRow,ite_eq_right hn,smul_zero]
def outside (a:Coeff H p) (v:Fin k→Scalar H) :=
  ∀ i,∀ x∈decode v a i,x∉spanAt v i.val
theorem diagonal (a:Coeff H p) (v:Fin k→Scalar H) (hd:outside a v)
    (i:Fin k) (b:Fin k→H) (hb:b∈coords a i):b i≠0:=by
  intro hz
  apply hd i (combine v b) (by rw [← coords_image]; exact mem_image_of_mem _ hb)
  rw [combine_eq]
  apply Submodule.sum_mem
  intro j _
  rcases lt_trichotomy j i with hj|rfl|hj
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  · rw [coords_zero a hj hb,zero_smul]
    exact Submodule.zero_mem _
theorem independent_rows (a:Coeff H p) (v:Fin k→Scalar H) (hd:outside a v)
    (b:Matrix H k) (hb : ∀ i,b i∈coords a i):LinearIndependent H b:=by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra h
  let S:=univ.filter fun j => c j≠0
  obtain ⟨m,hm,hmax⟩:=exists_max_image S id ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have he:=congrFun hc m
  rw [Finset.sum_apply (M:=fun _:Fin k => H)] at he
  rw [sum_eq_single m] at he
  · exact mul_ne_zero ((mem_filter.mp hm).2) (diagonal a v hd m _ (hb m)) he
  · intro j _ hj
    rw [Pi.smul_apply]
    by_cases hz:c j=0
    · rw [hz,zero_smul]
    have hle:j≤m:=hmax j (mem_filter.mpr ⟨mem_univ _,hz⟩)
    rw [coords_zero a (lt_of_le_of_ne hle hj) (hb j),smul_zero]
  · simp
theorem original_zero (a:Coeff H p) (v:Fin k→Scalar H) (hd:outside a v)
    (b:Matrix H k) (hb : ∀ i,b i∈coords a i)
    (L:Scalar H →ₗ[H] H) (hz : ∀ i,L (combine v (b i))=0) :
    ∀ i,L (v i)=0:=by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he:=hz i
    rw [combine_eq,map_sum,sum_eq_single i] at he
    · rw [map_smul,smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left (diagonal a v hd i _ (hb i))
    · intro j _ hj
      rw [map_smul]
      rcases lt_or_gt_of_ne hj with h|h
      · rw [ih j h,smul_zero]
      · rw [coords_zero a h (hb i),zero_smul]
    · simp
end
end Lvm6.ProjectedCode.Width25.Low.Cross
end SourceProjectedCrossingSumBasis
section SourceProjectedCrossingSumCover
namespace Lvm6.ProjectedCode.Width25.Low.Cross
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {H:Type} [Field H] {k:Nat} {p:Fin k→Nat}
abbrev Parts (k:Nat):=Finset (Option (Fin k))
def index (hk:k≤24):Option (Fin k) ↪ Fin 25 where
  toFun
    | none => 0
    | some i => (i.castLE hk).succ
  inj':=by
    intro i j hij
    cases i <;> cases j <;> simp_all
    exact (Fin.succ_ne_zero _ hij.symm)
theorem indices (hk:k≤24) (S:Parts k) (i:Fin 25)
    (hi:i∈S.map (index hk)):i.val≤k:=by
  obtain ⟨j,_,rfl⟩:=mem_map.mp hi
  cases j with
  | none => exact Nat.zero_le _
  | some j => exact j.isLt
theorem selected_value (hk:k≤24) (b:Matrix H k) (v:Fin k→Scalar H) (i:Fin k) :
    High.translate (Geometry.changeBasis b v) (index hk (some i))=combine v (b i):=by
  change High.translate (Geometry.changeBasis b v) (i.castLE hk).succ=_
  rw [High.translate,Fin.cons_succ,Geometry.changeBasis,Fin.val_castLE,dite_eq_left i.isLt,combine_eq]
def hit (L:Scalar H →ₗ[H] H) (z:H) (a:Coeff H p)
    (v:Fin k→Scalar H):Option (Fin k)→Prop
  | none => L 0=z
  | some i => 0 < count L z (decode v a i)
theorem hit_card (L:Scalar H →ₗ[H] H) (z:H) (a:Coeff H p) (v:Fin k→Scalar H) :
    (univ.filter (hit L z a v)).card=occupied L z 0 (decode v a):=by
  rw [card_filter,Fintype.sum_option,occupied]
  simp only [hit]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp_all
def options (a:Coeff H p) (S:Parts k) (i:Fin k) :=
  if some i∈S then coords a i else {unitRow H i}
def matrices (a:Coeff H p) (S:Parts k):Finset (Matrix H k) :=
  if S = ∅ ∨ S=univ then {unitRow H} else Fintype.piFinset (options a S)
theorem matrices_mem (a:Coeff H p) (S:Parts k) (b:Matrix H k)
    (hb:b∈matrices a S) (i:Fin k):b i∈coords a i:=by
  unfold matrices at hb
  split at hb
  · rw [mem_singleton.mp hb]
    exact mem_insert_self _ _
  · have hi:=Fintype.mem_piFinset.mp hb i
    unfold options at hi
    split at hi
    · exact hi
    · rw [mem_singleton.mp hi]
      exact mem_insert_self _ _
theorem representatives (hk:k≤24) (a:Coeff H p) (v:Fin k→Scalar H)
    (hd:outside a v) (L:Scalar H →ₗ[H] H) (z:H) (S:Parts k)
    (hs : ∀ i∈S,hit L z a v i) :
    ∃ b∈matrices a S,∀ i∈S,
      L (High.translate (Geometry.changeBasis b v) (index hk i))=z:=by
  have hex (i:Fin k) : ∃ c∈options a S i,some i∈S→L (combine v c)=z:=by
    by_cases hi:some i∈S
    · have hh:0 < count L z (decode v a i):=hs _ hi
      rw [count,← coords_image] at hh
      obtain ⟨x,hx⟩:=card_pos.mp hh
      obtain ⟨hm,he⟩:=mem_filter.mp hx
      obtain ⟨c,hc,rfl⟩:=mem_image.mp hm
      exact ⟨c,by rw [options,ite_eq_left hi]; exact hc,fun _ => he⟩
    · exact ⟨unitRow H i,by simp [options,hi],fun h => (hi h).elim⟩
  choose b hb he using hex
  by_cases h:S = ∅ ∨ S=univ
  · refine ⟨unitRow H,by rw [matrices,ite_eq_left h]; exact mem_singleton_self _,?_⟩
    rcases h with rfl|rfl
    · simp
    · have h0:L 0=z:=hs _ (mem_univ none)
      rw [map_zero] at h0
      subst z
      have hmem (i:Fin k):b i∈coords a i:=by simpa [options] using hb i
      have hz:=original_zero a v hd b hmem L (fun i => he i (mem_univ _))
      intro i _
      cases i with
      | none => exact map_zero L
      | some i => rw [selected_value,unit_eq,hz]
  · refine ⟨b,by rw [matrices,ite_eq_right h]; exact Fintype.mem_piFinset.mpr hb,?_⟩
    intro i hi
    cases i with
    | none => exact hs _ hi
    | some i => rw [selected_value,he i hi]
variable [Fintype H]
theorem one_row (hk:k≤24) (a:Coeff H p) (v:Fin k→Scalar H)
    (hd:outside a v) (L:Scalar H →ₗ[H] H) :
    ∃ (S:Parts k) (b:Matrix H k),b∈matrices a S∧S.card≠1 ∧
      (univ.sup fun z:H => occupied L z 0 (decode v a) - 1)=S.card - 1 ∧
      ∀ i∈S.map (index hk),∀ j∈S.map (index hk),
        L (High.translate (Geometry.changeBasis b v) i) =
          L (High.translate (Geometry.changeBasis b v) j):=by
  obtain ⟨z,_,hz⟩:=exists_mem_eq_sup univ univ_nonempty
    (fun z:H => occupied L z 0 (decode v a) - 1)
  let T:=univ.filter (hit L z a v)
  let S:=if T.card=1 then ∅ else T
  have hs:S.card≠1∧S ⊆ T∧T.card - 1=S.card - 1:=by
    dsimp only [S]
    split <;> simp_all
  obtain ⟨b,hb,he⟩:=representatives hk a v hd L z S
    (fun i hi => (mem_filter.mp (hs.2.1 hi)).2)
  refine ⟨S,b,hb,hs.1,hz.trans ?_,?_⟩
  · rw [← hit_card]
    exact hs.2.2
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hi
    obtain ⟨y,hy,rfl⟩:=mem_map.mp hj
    exact (he x hx).trans (he y hy).symm
abbrev Site (H:Type) (k:Nat):=Parts k × Matrix H k × High.State
def sites (hk:k≤24) (a:Coeff H p) (t:Fin (k+1)):Finset (Site H k) :=
  univ.filter fun z =>
    z.2.1∈matrices a z.1∧LinearIndependent H z.2.1 ∧
    High.labels z.2.2=z.1.map (index hk)∧High.loss z.2.2=t.val
abbrev Path (hk:k≤24) (a:Coeff H p) (l:Row→Fin (k+1)) :=
  (j:Row) → ↥(sites hk a (l j))
variable {hk:k≤24} {a:Coeff H p} {l:Row→Fin (k+1)}
def bases (d:Path hk a l):Geometry.BasisRows H k:=fun j => (d j).val.2.1
def states (d:Path hk a l):Row→High.State:=fun j => (d j).val.2.2
theorem valid (d:Path hk a l):Geometry.valid (bases d) (states d):=by
  refine ⟨fun j => (mem_filter.mp (d j).property).2.2.1,?_⟩
  intro j i hi
  rw [states,(mem_filter.mp (d j).property).2.2.2.1] at hi
  exact indices hk _ _ hi
theorem losses (d:Path hk a l) (j:Row):High.loss (states d j)=(l j).val :=
  (mem_filter.mp (d j).property).2.2.2.2
def eligible (d:Path hk a l):=allowance (List.ofFn p) < ∑ j,High.rank (states d j)
def events (P:Domain H) (hk:k≤24) (a:Coeff H p)
    (l:Row→Fin (k+1)) :=
  (univ.filter (eligible (hk:=hk) (a:=a) (l:=l))).biUnion
    fun d => Geometry.pattern P (bases d) (states d)
private theorem grouped {A B:Type} [Fintype A] [DecidableEq B]
    {D:A→Type} [∀ j,Fintype (D j)]
    (F : ∀ j,D j→Finset B) (q : ∀ j,D j→Prop) [∀ j,DecidablePred (q j)]
    (S:Finset B) (p:B→Prop) [DecidablePred p]
    (ha : ∀ x,p x → ∃ a,∃ d:D a,q a d∧x∈F a d) :
    S.filter p ⊆ univ.biUnion fun j => (univ.filter (q j)).biUnion (F j):=by
  intro x hx
  obtain ⟨a,d,hq,he⟩:=ha x (mem_filter.mp hx).2
  exact mem_biUnion.mpr ⟨a,mem_univ a,
    mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_univ d,hq⟩,he⟩⟩
theorem cover (P:Domain H) (hk:k≤24) (a:Coeff H p) :
    fixedViolation P allowance p a ⊆ univ.biUnion (events P hk a):=by
  unfold fixedViolation
  refine grouped (D:=Path hk a) (fun _ d => Geometry.pattern P (bases d) (states d))
    (fun _ => eligible) (univ:Finset (Table H)) _ ?_
  intro u hu
  refine hu.elim fun v hv => ?_
  have hd:outside a v:=hv.2.1
  choose S b hb hc he hit using fun j => one_row hk a v hd (Outer.rows P u j)
  obtain ⟨f,hf,hm⟩:=Geometry.cover_pattern P b v u (fun j => (S j).map (index hk))
    hv.1 (fun j => by rw [card_map]; exact hc j) hit
  have hr (j:Row):High.rank (f j)=(S j).card - 1:=by
    rw [High.rank,hf,card_map]
  have ht (j:Row):High.loss (f j) < k+1:=by
    have hx:High.loss (f j)≤High.rank (f j):=(f j).property.2
    have hs:=card_le_univ (S j)
    rw [Fintype.card_option,Fintype.card_fin] at hs
    rw [hr] at hx
    lia
  let l:Row→Fin (k+1):=fun j => ⟨_,ht j⟩
  have hmem (j:Row):(S j,b j,f j)∈sites hk a (l j):=by
    rw [sites,mem_filter_univ]
    exact ⟨hb j,independent_rows a v hd (b j) (matrices_mem a (S j) (b j) (hb j)),hf j,rfl⟩
  let d:Path hk a l:=fun j => ⟨_,hmem j⟩
  refine ⟨l,d,?_,hm⟩
  unfold eligible
  exact hv.2.2.trans_eq (sum_congr rfl fun j _ => (he j).trans (hr j).symm)
end
end Lvm6.ProjectedCode.Width25.Low.Cross
end SourceProjectedCrossingSumCover
section SourceProjectedCrossingSumWeights
namespace Lvm6.ProjectedCode.Width25.Low.Cross
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {H:Type} [Field H] {k:Nat} {p:Fin k→Nat}
def supports (k r:Nat) :=
  (univ:Parts k).powersetCard (if r=0 then 0 else r+1)
def multiplicity (p:Fin k→Nat) (S:Parts k) :=
  ∏ i,if some i∈S then p i else 1
def coeff (p:Fin k→Nat) (r:Nat) :=
  if r=0∨r=k then 1 else ∑ S∈supports k r,multiplicity p S
theorem matrix_count (a:Coeff H p) (hp : ∀ i,0 < p i) (S:Parts k) :
    (matrices a S).card≤multiplicity p S:=by
  unfold matrices multiplicity
  split
  · rw [card_singleton]
    apply Nat.one_le_iff_ne_zero.mpr
    apply prod_ne_zero_iff.mpr
    intro i _
    split
    · exact (hp i).ne'
    · exact one_ne_zero
  · rw [Fintype.card_piFinset]
    apply prod_le_prod
    intro i _
    unfold options
    split
    · exact coords_card a hp i
    · exact card_singleton _ |>.le
theorem endpoints (a:Coeff H p) (hk:2≤k) {r:Nat} (hr:r=0∨r=k) :
    (∑ S∈supports k r,(matrices a S).card)=1:=by
  rcases hr with hr|hr <;> subst r
  · simp [supports,matrices]
  · have he:supports k k={univ}:=by
      unfold supports
      rw [ite_eq_right (by lia),← show (univ:Parts k).card=k+1 by
        rw [card_univ,Fintype.card_option,Fintype.card_fin]]
      exact powersetCard_self _
    simp [he,matrices]
variable [Fintype H] {hk:k≤24} {t:Fin (k+1)} {a:Coeff H p}
theorem site_rank (z:Site H k) (hz:z∈sites hk a t) :
    High.rank z.2.2=z.1.card - 1:=by
  rw [High.rank,(mem_filter.mp hz).2.2.2.1,card_map]
theorem site_range (z:Site H k) (hz:z∈sites hk a t) :
    High.rank z.2.2∈Ico t.val (k+1):=by
  rw [mem_Ico]
  have hu:=card_le_univ z.1
  rw [Fintype.card_option,Fintype.card_fin] at hu
  refine ⟨?_,?_⟩
  · rw [← (mem_filter.mp hz).2.2.2.2]
    exact z.2.2.property.2
  · rw [site_rank z hz]
    lia
theorem same_site {z w:Site H k} (hz:z∈sites hk a t) (hw:w∈sites hk a t)
    (hs:z.1=w.1) (hb:z.2.1=w.2.1):z=w:=by
  have h₁:=(mem_filter.mp hz).2.2.2
  have h₂:=(mem_filter.mp hw).2.2.2
  refine Prod.ext hs (Prod.ext hb (Subtype.ext (Prod.ext ?_ (Fin.ext (h₁.2.trans h₂.2.symm)))))
  exact h₁.1.trans ((congrArg (fun S:Parts k => S.map (index hk)) hs).trans h₂.1.symm)
theorem count_rank (hk:k≤24) (hl:2≤k) (a:Coeff H p)
    (hp : ∀ i,0 < p i) (t:Fin (k+1)) (r:Nat) :
    ((sites hk a t).filter fun z => High.rank z.2.2=r).card≤coeff p r:=by
  let U:=(sites hk a t).filter fun z => High.rank z.2.2=r
  have hmap (z:Site H k) (hz:z∈U):z.1∈supports k r:=by
    obtain ⟨hs,he⟩:=mem_filter.mp hz
    rw [site_rank z hs] at he
    have hn:(High.labels z.2.2).card≠1:=z.2.2.property.1
    rw [(mem_filter.mp hs).2.2.2.1,card_map] at hn
    rw [supports,mem_powersetCard]
    exact ⟨subset_univ _,by split <;> lia⟩
  have hpart (S:Parts k) :
      (U.filter (fun z => z.1=S)).card≤(matrices a S).card:=by
    apply card_le_card_of_injOn (fun z:Site H k => z.2.1)
    · intro z hz
      obtain ⟨h,he⟩:=mem_filter.mp hz
      rw [← he]
      exact (mem_filter.mp (mem_filter.mp h).1).2.1
    · intro z hz w hw hb
      obtain ⟨h₁,e₁⟩:=mem_filter.mp hz
      obtain ⟨h₂,e₂⟩:=mem_filter.mp hw
      exact same_site (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 (e₁.trans e₂.symm) hb
  have hsum:=sum_fiberwise_of_maps_to (g:=Prod.fst) hmap (fun _ => (1:Nat))
  simp only [sum_const,smul_eq_mul,mul_one] at hsum
  change U.card≤_
  rw [← hsum]
  refine (sum_le_sum fun S _ => hpart S).trans ?_
  unfold coeff
  split
  · rename_i h
    exact (endpoints a hl h).le
  · exact sum_le_sum fun S _ => matrix_count a hp S
def factor (x:ℝ≥0) (r t:Nat):=x^r * High.degree r t
def mass (p:Fin k→Nat) (x:ℝ≥0) (t:Fin (k+1)) :=
  ∑ r∈Ico t.val (k+1),(coeff p r:ℝ≥0) * factor x r t.val
theorem site_mass (hk:k≤24) (hl:2≤k) (a:Coeff H p)
    (hp : ∀ i,0 < p i) (t:Fin (k+1)) (x:ℝ≥0) :
    (∑ z : ↥(sites hk a t),factor x (High.rank z.val.2.2) t.val)≤mass p x t:=by
  rw [sum_coe_sort (sites hk a t) (fun z => factor x (High.rank z.2.2) t.val)]
  rw [← sum_fiberwise_of_maps_to (g:=fun z:Site H k => High.rank z.2.2)
    (t:=Ico t.val (k+1)) (fun z hz => site_range z hz)]
  apply sum_le_sum
  intro r _
  refine le_trans ?_ (mul_le_mul_left (Nat.cast_le.mpr (count_rank hk hl a hp t r)) _)
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]).le
end
end Lvm6.ProjectedCode.Width25.Low.Cross
end SourceProjectedCrossingSumWeights
section SourceProjectedCrossingSumCycle
namespace Lvm6.ProjectedCode.Width25.Low.Cross
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {H:Type} [Field H] [Fintype H] {k:Nat} {p:Fin k→Nat}
def gap (i j:Fin (k+1)):=i.val - j.val + (j.val - i.val)
def kernel (p:Fin k→Nat) (x ρ:ℝ≥0) (i j:Fin (k+1)) :=
  mass p x j * ρ^(gap i j)
theorem rotate (p:Fin k→Nat) (x ρ:ℝ≥0) (l:Row→Fin (k+1)) :
    (∏ j,mass p x (l j) * ρ^(gap (l j) (l (j+1)))) =
      High.cycle (kernel p x ρ) l:=by
  have h:=Equiv.prod_comp (Equiv.addRight (1:Row)) (fun j => mass p x (l j))
  simp only [High.cycle,kernel,prod_mul_distrib]
  rw [← h]
  rfl
theorem paths (hk:k≤24) (hl:2≤k) (a:Coeff H p)
    (hp : ∀ i,0 < p i) (x ρ:ℝ≥0) (l:Row→Fin (k+1)) :
    (∑ d:Path hk a l,High.cycle (Geometry.weight x ρ) (states d)) ≤
      High.cycle (kernel p x ρ) l:=by
  let f:=fun (j:Row) (z : ↥(sites hk a (l j))) =>
    factor x (High.rank z.val.2.2) (l j).val * ρ^(gap (l j) (l (j+1)))
  have he (d:Path hk a l) :
      High.cycle (Geometry.weight x ρ) (states d) = ∏ j,f j (d j):=by
    apply prod_congr rfl
    intro j _
    rw [Geometry.weight,Geometry.jump,losses,losses]
    rfl
  simp_rw [he]
  rw [← Fintype.prod_sum f,← rotate]
  apply prod_le_prod
  intro j _
  unfold f
  rw [← sum_mul]
  exact mul_le_mul_left (site_mass hk hl a hp (l j) x) _
theorem add_bounds {A B:Type} [Fintype A] [DecidableEq B] (s:Finset A)
    (F:A→Finset B) (c:A→ℝ≥0) (y D Z:ℝ≥0)
    (h : ∀ i∈s,((F i).card:ℝ≥0) * y≤D * c i)
    (hz:(∑ i,c i)≤Z):((s.biUnion F).card:ℝ≥0) * y≤D * Z:=by
  refine (mul_le_mul_left (High.union_card s F) y).trans ?_
  rw [sum_mul]
  apply (sum_le_sum h).trans
  rw [← mul_sum]
  exact mul_le_mul_right ((sum_le_sum_of_subset (subset_univ s)).trans hz) _
theorem add_filtered {A B:Type} [Fintype A] [DecidableEq B]
    (q:A→Prop) [DecidablePred q] (F:A→Finset B) (c:A→ℝ≥0) (y D Z:ℝ≥0)
    (h : ∀ i,q i→((F i).card:ℝ≥0) * y≤D * c i)
    (hz:(∑ i,c i)≤Z):(((univ.filter q).biUnion F).card:ℝ≥0) * y≤D * Z :=
  add_bounds _ F c y D Z (fun i hi => h i (mem_filter.mp hi).2) hz
theorem events_count (P:Domain H) (hq:Fintype.card H=2^32)
    (geo:Geometry.estimate P) (hk:k≤24) (hl:2≤k) (a:Coeff H p)
    (hp : ∀ i,0 < p i) (x ρ:ℝ≥0) (hr:(k / 2^32:ℝ≥0)≤ρ^2)
    (hx:1≤2^32*x) (l:Row→Fin (k+1)) :
    ((events P hk a l).card:ℝ≥0) * (2^32*x)^(allowance (List.ofFn p)+1) ≤
      Fintype.card (Table H) * 2^(32*(k*65536)) * High.cycle (kernel p x ρ) l:=by
  exact add_filtered (eligible (hk:=hk) (a:=a) (l:=l))
    (fun d => Geometry.pattern P (bases d) (states d))
    (fun d => High.cycle (Geometry.weight x ρ) (states d)) _ _ _
    (fun d hd => Geometry.weighted_pattern P hq geo hl hk _ _ (valid d) x ρ hr hx hd)
    (paths hk hl a hp x ρ l)
theorem count (P:Domain H) (hq:Fintype.card H=2^32)
    (geo:Geometry.estimate P) (hk:k≤24) (hl:2≤k) (a:Coeff H p)
    (hp : ∀ i,0 < p i) (w:Transfer) (ρ:ℝ≥0)
    (hr:(k / 2^32:ℝ≥0)≤ρ^2) (hx:1≤2^32*w.x)
    (v:Fin (k+1)→ℝ≥0) (hv : ∀ i,0 < v i)
    (hz : ∀ i,∑ j,kernel p w.x ρ i j * v j≤w.Z * v i) :
    w.count P p a:=by
  have ht:=High.cycle_bound (kernel p w.x ρ) v w.Z hv hz 4194303
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at ht
  unfold Transfer.count
  refine (mul_le_mul_left (Nat.cast_le.mpr (card_le_card (cover P hk a))) _).trans ?_
  exact add_bounds univ (events P hk a) (High.cycle (kernel p w.x ρ)) _ _ _
    (fun l _ => events_count P hq geo hk hl a hp w.x ρ hr hx l) ht
end
end Lvm6.ProjectedCode.Width25.Low.Cross
end SourceProjectedCrossingSumCycle
section SourceProjectedCrossingSumVector
namespace Lvm6.ProjectedCode.Width25.Low.Cross
open Finset
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
variable {k:Nat} {p:Fin k→Nat} {R:ℝ≥0}
theorem geometric (hR:1 < R) (n:Nat) :
    (∑ j∈range n,(1/R)^(j+1))≤1/(R-1):=by
  have hr:=zero_lt_one.trans hR
  have hs:=tsub_pos_of_lt hR
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ _ (_+1)]
    rw [← sum_mul,pow_one]
    refine (add_le_add_left (mul_le_mul_left ih (1/R)) _).trans ?_
    rw [mul_one_div,← add_div,div_le_iff₀ hr,div_mul_eq_mul_div,one_mul,
      le_div_iff₀ hs,add_mul,div_mul_cancel₀ _ hs.ne',one_mul,add_comm,tsub_add_cancel_of_le hR.le]
theorem side (hR:1 < R) (i:Fin (k+1)) (S:Finset (Fin k))
    (h:(∀ j∈S,j.succ < i)∨(∀ j∈S,i < j.succ)) :
    (∑ j∈S,(1/R)^(gap i j.succ))≤1/(R-1):=by
  have hp (j:Fin k) (hj:j∈S):0 < gap i j.succ:=by
    unfold gap
    rcases h with h|h
    · exact Nat.add_pos_left (Nat.sub_pos_of_lt (h j hj)) _
    · rw [Nat.add_comm]
      exact Nat.add_pos_left (Nat.sub_pos_of_lt (h j hj)) _
  refine le_trans ?_ (geometric hR k)
  apply sum_le_sum_of_injOn (fun j => gap i j.succ - 1)
  · intro a ha b hb he
    have he' : gap i a.succ - 1 + 1 = gap i b.succ - 1 + 1 := congrArg Nat.succ he
    rw [Nat.sub_add_cancel (hp a ha),
      Nat.sub_add_cancel (hp b hb),gap,gap] at he'
    apply Fin.succ_injective k
    apply Fin.ext
    rcases h with h|h
    · have h₁ : a.succ.val ≤ i.val := (h a ha).le
      have h₂ : b.succ.val ≤ i.val := (h b hb).le
      simp only [Nat.sub_eq_zero_of_le h₁,Nat.sub_eq_zero_of_le h₂,Nat.add_zero] at he'
      exact (Nat.sub_sub_self h₁).symm.trans
        ((congrArg (fun x => i.val - x) he').trans (Nat.sub_sub_self h₂))
    · have h₁ : i.val ≤ a.succ.val := (h a ha).le
      have h₂ : i.val ≤ b.succ.val := (h b hb).le
      rw [Nat.sub_eq_zero_of_le h₁,Nat.sub_eq_zero_of_le h₂,Nat.zero_add,Nat.zero_add] at he'
      exact (Nat.sub_add_cancel h₁).symm.trans
        ((congrArg (fun x => x + i.val) he').trans (Nat.sub_add_cancel h₂))
  · intro x hx
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hx
    rw [mem_range]
    have hk : gap i j.succ ≤ k := by
      unfold gap
      rcases h with h|h
      · rw [Nat.sub_eq_zero_of_le (h j hj).le,Nat.add_zero]
        exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt)
      · rw [Nat.sub_eq_zero_of_le (h j hj).le,Nat.zero_add]
        exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.succ.isLt)
    exact lt_of_lt_of_le (Nat.sub_lt (hp j hj) Nat.one_pos) hk
  · intro j hj
    rw [Nat.sub_add_cancel (hp j hj)]
  · exact fun _ _ _ => zero_le
theorem tail (hR:1 < R) (i:Fin (k+1)) :
    (∑ j:Fin k,(1/R)^(gap i j.succ))≤(R+1)/(R-1):=by
  let D:=univ.filter fun j:Fin k => j.succ=i
  let S:=univ.filter fun j:Fin k => ¬j.succ=i
  have h₀:(∑ j∈D,(1/R)^(gap i j.succ))≤1:=by
    have hc:D.card≤1:=card_le_one.mpr fun a ha b hb =>
      Fin.succ_injective _ (((mem_filter.mp ha).2).trans ((mem_filter.mp hb).2).symm)
    have he : ∀ j∈D,(1/R)^(gap i j.succ)≤1:=by
      intro j hj
      simp [gap,(mem_filter.mp hj).2]
    refine (sum_le_card_nsmul _ _ _ he).trans ?_
    rw [nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  have h₁:=side hR i (S.filter fun j => j.succ < i)
    (Or.inl (fun j hj => (mem_filter.mp hj).2))
  have h₂:=side hR i (S.filter fun j => ¬j.succ < i)
    (Or.inr (fun j hj => lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hj).2)
      (Ne.symm (mem_filter.mp (mem_filter.mp hj).1).2)))
  have hu:=add_le_add h₁ h₂
  rw [sum_filter_add_sum_filter_not] at hu
  rw [← sum_filter_add_sum_filter_not univ (fun j:Fin k => j.succ=i)]
  refine (add_le_add h₀ hu).trans ?_
  have hs:=tsub_pos_of_lt hR
  rw [le_div_iff₀ hs,add_mul,one_mul,add_mul,div_mul_cancel₀ _ hs.ne',
    ← add_assoc,tsub_add_cancel_of_le hR.le]
def denominator (k:Nat):ℝ≥0 := ↑(Nat.sqrt (2^32/k))
theorem denominator_gt (hk:k≤24) (hl:2≤k):1 < denominator k:=by
  have h:2≤Nat.sqrt (2^32/k):=Nat.le_sqrt.mpr
    ((Nat.le_div_iff_mul_le (by lia:0 < k)).mpr (by lia))
  unfold denominator
  exact_mod_cast (show 1 < Nat.sqrt (2^32/k) by lia)
theorem denominator_sq (hk:k≤24) (hl:2≤k) :
    (k/2^32:ℝ≥0)≤(1/denominator k)^2:=by
  have hp:=zero_lt_one.trans (denominator_gt hk hl)
  rw [one_div_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_two,denominator]
  exact_mod_cast (Nat.mul_le_mul_left k (Nat.sqrt_le (2^32/k))).trans (Nat.mul_div_le _ _)
def vector (R t:ℝ≥0) (i:Fin (k+1)):=if i=0 then 1 else t/R
theorem vector_pos (hR:1 < R) {t:ℝ≥0} (ht:0 < t) (i:Fin (k+1)) :
    0 < vector R t i:=by
  rw [vector]
  split
  · exact one_pos
  · exact div_pos ht (zero_lt_one.trans hR)
theorem positives {x T:ℝ≥0} (hT : ∀ j:Fin k,mass p x j.succ≤T)
    (R t:ℝ≥0) (i:Fin (k+1)) :
    (∑ j:Fin k,kernel p x (1/R) i j.succ * vector R t j.succ) ≤
      (T * ∑ j:Fin k,(1/R)^(gap i j.succ)) * (t/R):=by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro j _
  rw [kernel,vector,ite_eq_right (Fin.succ_ne_zero _)]
  exact mul_le_mul_left (mul_le_mul_left (hT j) _) _
theorem rows {x C T t Z:ℝ≥0} (hR:1 < R) (ht:0 < t) (hC:mass p x 0≤C)
    (hT : ∀ j:Fin k,mass p x j.succ≤T)
    (h₀:C + T*t/(R*(R-1))≤Z)
    (h₁:C/t + T*((R+1)/(R-1))≤Z) (i:Fin (k+1)) :
    ∑ j,kernel p x (1/R) i j * vector R t j≤Z * vector R t i:=by
  rw [Fin.sum_univ_succ,kernel,vector,ite_eq_left rfl,mul_one]
  have hu:=positives hT R t i
  by_cases hi:i=0
  · subst i
    have hs:=side hR (0:Fin (k+1)) univ (Or.inr (fun j _ => Fin.succ_pos _))
    rw [show gap (0:Fin (k+1)) 0=0 by simp [gap],pow_zero,mul_one,
      vector,ite_eq_left rfl,mul_one]
    refine (add_le_add hC (hu.trans (mul_le_mul_left (mul_le_mul_right hs _) _))).trans ?_
    rw [mul_one_div,div_mul_div_comm,mul_comm (R-1) R]
    exact h₀
  · have hz:i.val≠0:=fun e => hi (Fin.ext e)
    have hg:1≤gap i 0:=by simp only [gap,Fin.val_zero]; lia
    have hr:1 / R≤1:=(one_div_le_one_div_of_le one_pos hR.le).trans (by simp)
    have hh:=(pow_le_pow_of_le_one zero_le hr hg).trans_eq (pow_one _)
    rw [vector,ite_eq_right hi]
    refine (add_le_add (mul_le_mul' hC hh)
      (hu.trans (mul_le_mul_left (mul_le_mul_right (tail hR i) _) _))).trans ?_
    refine le_trans ?_ (mul_le_mul_left h₁ (t/R))
    rw [add_mul,mul_one_div,← mul_div_assoc (C/t),div_mul_cancel₀ _ ht.ne']
end
end Lvm6.ProjectedCode.Width25.Low.Cross
end SourceProjectedCrossingSumVector
section SourceProjectedCrossingSum
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
variable {H:Type} [Field H] [Fintype H] {k:Nat} {p:Fin k→Nat}
namespace Cross
def rowCheck (p:Fin k→Nat) (w:Transfer):Prop :=
  let R:=denominator k
  ∃ C T t:ℝ≥0,0 < t∧mass p w.x 0≤C∧(∀ j:Fin k,mass p w.x j.succ≤T) ∧
    C + T*t/(R*(R-1))≤w.Z∧C/t + T*((R+1)/(R-1))≤w.Z
private def equation (A:Type):DecidableEq A:=Classical.typeDecidableEq _
/-- A single incidence estimate for the cyclic parent suffices for
    all the translated coefficient arrays. -/
theorem count_of_check (P:Domain H) {dec:DecidableEq H}
    (hq:Fintype.card H=2^32) (geo : @Geometry.estimate H _ _ dec P)
    (hk:k≤24) (hl:2≤k) (hp : ∀ i,0 < p i)
    (w:Transfer) (hx:1≤2^32*w.x) (hw:rowCheck p w) (a:Coeff H p) :
    w.count P p a:=by
  obtain ⟨C,T,t,ht,hC,hT,h₀,h₁⟩:=hw
  have hr:=denominator_gt hk hl
  rw [Subsingleton.elim dec (equation H)] at geo
  exact count P hq geo hk hl a hp w (1/denominator k) (denominator_sq hk hl) hx (vector (denominator k) t)
    (vector_pos hr ht) (rows hr ht hC hT h₀ h₁)
abbrev Witness:=Nat→Nat→Nat→Nat→Transfer
def costCheck (W:Witness):Prop :=
  ∀ m k h g,2≤k→k≤24→k < m→m≤37 →
    (m+k-2)/k≤h→h≤m-k →
    (if k=2 then 2≤g∧g < m∧h=max (g-1) (m-g) else g=0) →
    (W m k h g).check m k h g
def profileCheck (W:Witness):Prop :=
  ∀ {k:Nat},2≤k→k≤24 → ∀ p:Fin k→Nat,(∀ i,0 < p i) →
    (∑ i,p i)≤36 → ∀ g,(if k=2 then ∃ i:Fin k,i.val=0∧g=p i + 1 else g=0) →
    let w:=W ((∑ i,p i)+1) k (univ.sup p) g
    w.bound≤allowance (List.ofFn p)∧rowCheck p w
theorem line_index (p:Fin k→Nat) (hp : ∀ i,0 < p i) (g:Nat)
    (hg:if k=2 then ∃ i:Fin k,i.val=0∧g=p i + 1 else g=0) :
    let m:=(∑ i,p i) + 1
    if k=2 then 2≤g∧g < m∧univ.sup p=max (g-1) (m-g) else g=0:=by
  obtain ⟨j,hj,_⟩:=profile_index p hp
  by_cases he:k=2 <;> simp only [he,ite_true,ite_false] at hg hj ⊢
  · obtain ⟨u,hu,hu'⟩:=hg
    obtain ⟨hj₁,hj₂,hj₃,v,hv,hv'⟩:=hj
    have huv:u=v:=Fin.ext (hu.trans hv.symm)
    rw [hu',huv,← hv']
    exact ⟨hj₁,hj₂,hj₃⟩
  · exact hg
end Cross
variable [DecidableEq H]
theorem fixedRare_of_geometry (P:Domain H) (lift:Fin (2^32) ≃ H)
    (geo:Geometry.estimate P) (W:Cross.Witness)
    (cost:Cross.costCheck W) (profiles:Cross.profileCheck W) :
    fixedRare P allowance:=by
  apply fixedRare_of_transfer P lift W cost
  intro r hl hk p hp hs g hg
  obtain ⟨hb,hw⟩:=profiles hl hk p hp hs g hg
  obtain ⟨hm,hh,hu⟩:=profile_range p hp hl
  have ht:=cost _ _ _ g hl hk hm (by lia) hh hu (Cross.line_index p hp g hg)
  exact ⟨hb,Cross.count_of_check P (card_field lift) geo hk hl hp _ ht.1.le hw⟩
end
end Lvm6.ProjectedCode.Width25.Low
end SourceProjectedCrossingSum
section SourceProjectedCrossingSumFee
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
def D:=2^96
def q:=2^32
def trial (x zn zd:Nat):Nat→Nat→Nat→Nat
  | 0,b,f => D * x^b * zd / (zn * 2^f)
  | n+1,b,f => min (64*D) ((trial x zn zd n (b/2) (f/2))^2 * x^(b%2) / (D*2^(f%2)))
def first (s h:Nat):=s * (s-1)/2+h*s
def Cn (m r h x:Nat) :=
  let s:=m-h
  if r=2 then q*q+first s h*x*q+x*x
  else (q+x)^s * (q+h*x) - q^s*(q+(m-1)*x)
def Cd (m r h x:Nat):=if r=2 then q*q else q^(m-h)*x
def Tn (m r h x:Nat) :=
  let s:=m-h
  let d:=Cd m r h x
  first s h*x*d+s*x*(Cn m r h x-d)
def Zn (m r h x:Nat) :=
  let C:=Cn m r h x
  let T:=Tn m r h x
  max (C*q*10000*9999+T*32) (C*2^27*10000*9999 + T*10000*10001)
def Zd (m r h x:Nat):=Cd m r h x*q*10000*9999
-- Normalize the small indices once so that different ranks with the same
-- index can share the corresponding list traversal during kernel reduction.
private def withIndex {α : Type} (i:Nat) (f:Nat→α):α :=
  Nat.casesOn (Nat.add i 1) (f 0) f
private theorem withIndex_eq {α : Type} (i:Nat) (f:Nat→α): withIndex i f=f i := rfl
def credit (m r h g:Nat) :=
  if r=2 then plane.getD m 0 - ((g-2)*84121 + withIndex (m-g) (fun i => plane.getD i 0))
  else envelope.getD m 0 - (envelope.getD h 0 + withIndex (m-r+1-h) (fun i => envelope.getD i 0))
def cost (m r g:Nat) :=
  172+m+32*(r*65536+if r=2 then g-2+2*(m-g-1) else r*(m-r-1))
private def okSpec (m r h g x:Nat):Bool :=
  decide (1 < x) && decide ((m-h)*x≤q) &&
    decide ((r+1)*D≤trial x (Zn m r h x) (Zd m r h x) 22 (credit m r h g+1) (cost m r g))
-- In each squaring the denominator is 2^(96 + f%2). Shift by that
-- exponent, then use truncated subtraction to cap the result at 64D.
private def square (x:Nat) (k:Nat→Nat→Nat) (b f:Nat):Nat :=
  let prev:=k (Nat.div b 2) (Nat.div f 2)
  let num:=Nat.mul (Nat.pow prev 2) (Nat.pow x (Nat.mod b 2))
  let v:=Nat.shiftRight num (Nat.add 96 (Nat.mod f 2))
  let cap:=Nat.mul 64 D
  Nat.sub cap (Nat.sub cap v)
private def fastTrial (x zn zd n:Nat):Nat→Nat→Nat :=
  Nat.rec (motive:=fun _ => Nat→Nat→Nat)
    (fun b f => Nat.div (Nat.mul (Nat.mul D (Nat.pow x b)) zd) (Nat.mul zn (Nat.pow 2 f)))
    (fun _ => square x) n
private theorem fastTrial_eq (x zn zd n b f:Nat) : fastTrial x zn zd n b f=trial x zn zd n b f:=by
  induction n generalizing b f with
  | zero => rfl
  | succ n ih =>
    let prev:=fastTrial x zn zd n (b/2) (f/2)
    change 64*D-(64*D-((prev^2*x^(b%2)) >>> (96+f%2)))=_
    unfold prev
    rw [ih,Nat.shiftRight_eq_div_pow,pow_add,Nat.sub_sub_eq_min,trial]
    rfl
-- Compose the step 8 + 8 + 4 + 2 times. This is definitionally equal to
-- fastTrial at 22 rounds, as used in scaledTrial_eq below.
private def full22 (x zn zd b f:Nat):Nat :=
  let base:=fastTrial x zn zd 0
  let two:=fun k => square x (square x k)
  let four:=fun k => two (two k)
  let eight:=fun k => four (four k)
  eight (eight (four (two base))) b f
-- Once a positive trial reaches its cap, its numerator is at least
-- (64*D)^2 and its denominator is at most 2*D at every subsequent step.
private theorem trial_saturated (x zn zd n k b f:Nat) (hx:0<x)
    (h:trial x zn zd n (b/2^k) (f/2^k)=64*D) :
    trial x zn zd (n+k) b f=64*D := by
  induction k generalizing b f with
  | zero => simpa using h
  | succ k ih =>
    have prev : trial x zn zd (n+k) (b/2) (f/2) = 64*D := by
      apply ih
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_succ']
      exact h
    rw [Nat.add_succ,trial,prev]
    apply min_eq_left
    have hD : 0 < D := by decide
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hD (Nat.pow_pos (by decide)))).mpr
    have hb : 2^(f%2) ≤ 2 := by
      exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (Nat.mod_lt f (by decide : 0 < 2)))
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)).trans
      ((by decide : 64*D*(D*2) ≤ (64*D)^2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hx)))

-- For a trial below the cap, replace each truncating division by an
-- exact upper estimate for the numerator. Using a floor of 1024 on each
-- stored value absorbs one unit of rounding at a cost factor 1025/1024.
private def unitScale : Nat := 1025 * 2^86
private theorem unit_step (v a t:Nat) (ha:a≤2^27) (ht:0<t) :
    max 1024 v ^ 2 * a ≤ max 1024 (v^2*a/(D*t)) * unitScale * t := by
  have hD : 0 < D := by decide
  let w:=v^2*a/(D*t)
  rcases le_total v 1024 with hv|hv
  · rw [max_eq_left hv]
    exact (Nat.mul_le_mul_left _ ha).trans ((by decide : 1024^2 * 2^27 ≤ 1024*unitScale).trans
      ((Nat.mul_le_mul_right _ (le_max_left 1024 w)).trans (Nat.le_mul_of_pos_right _ ht)))
  rw [max_eq_right hv]
  have h := Nat.lt_mul_div_succ (v^2*a) (Nat.mul_pos hD ht)
  change v^2*a < D*t*(w+1) at h
  rw [Nat.mul_comm _ (w+1),← Nat.mul_assoc] at h
  have hw : (w+1)*D ≤ max 1024 w * unitScale := by
    rw [Nat.succ_mul]
    change w*D+D ≤ max 1024 w * (D+2^86)
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right D (le_max_right 1024 w))
      (Nat.mul_le_mul_right (2^86) (le_max_left 1024 w))
  exact h.le.trans (Nat.mul_le_mul_right t hw)

private theorem mod_step (b n:Nat): b % (2*n) = 2 * (b/2 % n) + b%2 := by
  have h:=Nat.mod_add_div (b%(2*n)) 2
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod,Nat.add_comm] at h
  exact h.symm

private theorem trial_upper (x zn zd k b f:Nat) (hx:0<x) (hu:x≤2^27)
    (hlt:trial x zn zd k b f < 64*D) :
    trial x zn zd 0 (b/2^k) (f/2^k) ^ (2^k) * x^(b%2^k) ≤
      max 1024 (trial x zn zd k b f) * unitScale^(2^k-1) * 2^(f%2^k) := by
  induction k generalizing b f with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    let v:=trial x zn zd k (b/2) (f/2)
    have hv:v < 64*D := by
      by_contra! h
      let a:=x^(b%2)
      have ha:0<a:=Nat.pow_pos hx
      have hf:2^(f%2)≤2:=Nat.pow_le_pow_right (by decide)
        (Nat.le_of_lt_succ (Nat.mod_lt f (by decide:0<2)))
      refine (Nat.not_le_of_gt hlt) ?_
      rw [trial,le_min_iff]
      refine ⟨le_rfl, (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0<D) (Nat.pow_pos (by decide)))).mpr ?_⟩
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hf)).trans
        ((by decide : 64*D*(D*2) ≤ (64*D)^2).trans
          ((Nat.pow_le_pow_left h 2).trans (Nat.le_mul_of_pos_right _ ha)))
    have h₁:=ih (b/2) (f/2) hv
    have ha : x^(b%2) ≤ 2^27 :=
      (Nat.pow_le_pow_right hx (Nat.le_of_lt_succ (Nat.mod_lt b (by decide : 0 < 2)))).trans
        (by simpa using hu : x^1 ≤ 2^27)
    have h₂:=unit_step v (x^(b%2)) (2^(f%2)) ha (Nat.pow_pos (by decide))
    rw [trial] at hlt ⊢
    rw [min_eq_right (lt_of_not_ge (fun h => (Nat.not_le_of_gt hlt) (le_min le_rfl h))).le]
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at h₁
    rw [pow_succ' 2 k,mod_step b,mod_step f]
    have double (n:Nat) (h:0<n):2*n-1=2*(n-1)+1:=by
      cases n with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ n => rw [Nat.mul_succ]; rfl
    have hp:=double (2^k) (Nat.pow_pos (by decide))
    have sq (u n:Nat): u^(2*n)=(u^n)^2 := by rw [Nat.mul_comm 2 n,pow_mul]
    rw [hp,pow_add unitScale,pow_one,pow_add x,pow_add 2 _ (f%2),sq _ (2^k),sq unitScale (2^k-1),
      sq x (b/2%2^k),sq 2 (f/2%2^k),←mul_assoc,←mul_pow]
    refine (Nat.mul_le_mul_right (x^(b%2)) (Nat.pow_le_pow_left h₁ 2)).trans ?_
    rw [mul_pow,mul_pow]
    unfold v at h₂
    exact le_trans (le_of_eq (by ac_rfl : _ = max 1024 (trial x zn zd k (b/2) (f/2)) ^ 2 * x^(b%2) *
      (unitScale^(2^k-1))^2 * (2^(f/2%2^k))^2)) (le_trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h₂)) (le_of_eq (by ac_rfl)))

private def run22 (x zn zd b f:Nat):Nat :=
  let seed:=Nat.div (Nat.mul 16777216 zd) (Nat.mul zn (Nat.pow 2 (Nat.div f 4194304)))
  let a:=Nat.div b 8192
  let t:=Nat.div f 8192
  cond (Nat.ble 1 x && Nat.ble x 134217728 &&
    Nat.ble (Nat.pow 2 (Nat.add 12295 (Nat.mod t 512)))
      (Nat.mul (Nat.pow seed 512) (Nat.pow x (Nat.mod a 512))))
    (Nat.mul 64 D) (full22 x zn zd b f)
private theorem run22_eq (x zn zd b f:Nat) :
    run22 x zn zd b f=fastTrial x zn zd 22 b f := by
  unfold run22
  simp only [Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
  split
  · next h =>
      rw [fastTrial_eq]
      have hx:0<x:=h.1.1
      have hu:x≤2^27:=h.1.2
      symm
      apply trial_saturated x zn zd 9 13 b f hx
      refine le_antisymm (by rw [show 9=8+1 by rfl,trial];exact min_le_left _ _) ?_
      by_contra! hlt
      have up:=trial_upper x zn zd 9 (b/8192) (f/8192) hx hu hlt
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul] at up
      let seed:=16777216*zd / (zn*2^(f/4194304))
      have hs : 2^72 * seed ≤ trial x zn zd 0 (b/4194304) (f/4194304) := by
        rw [trial]
        refine (Nat.mul_div_le_mul_div_assoc _ _ _).trans (Nat.div_le_div_right ?_)
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right zd (Nat.le_mul_of_pos_right D (Nat.pow_pos hx))
      have hh : 2^49159 * 2^((f/8192)%512) ≤
          trial x zn zd 0 (b/4194304) (f/4194304) ^ 512 * x^(b/8192%512) := by
        have lower:2^(12295+(f/8192)%512) ≤ seed^512 * x^(b/8192%512) := h.2
        have bound:=Nat.mul_le_mul_left ((2^72)^512) lower
        rw [← Nat.mul_assoc,← mul_pow] at bound
        refine le_trans ?_ (bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 512)))
        rw [← pow_mul,← pow_add,← pow_add,← Nat.add_assoc]
      have hit : 2^49159 * 2^((f/8192)%512) ≤
          max 1024 (trial x zn zd 9 (b/8192) (f/8192)) * unitScale^511 * 2^((f/8192)%512) :=
        hh.trans up
      have htop:max 1024 (trial x zn zd 9 (b/8192) (f/8192)) ≤ 64*D :=
        max_le (by decide) hlt.le
      exact (Nat.not_lt_of_ge hit) (Nat.mul_lt_mul_of_pos_right
        (lt_of_le_of_lt (Nat.mul_le_mul_right _ htop) (by decide +kernel : 64*D*unitScale^511 < 2^49159))
        (Nat.pow_pos (by decide)))
  · rfl
-- Use the kernel's Nat operations to evaluate the numerator and denominator
-- directly. The next lemma checks both expressions against Zn and Zd.
section
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
private def scaledTrial (m r h x b f:Nat):Nat :=
  let s:=m -ₙ h
  let a:=Nat.div (s *ₙ (s -ₙ 1)) 2 +ₙ h *ₙ s
  let c:=if r=2 then q *ₙ q +ₙ a *ₙ x *ₙ q +ₙ x *ₙ x
    else Nat.pow (q +ₙ x) s *ₙ (q +ₙ h *ₙ x) -ₙ Nat.pow q s *ₙ (q +ₙ (m -ₙ 1) *ₙ x)
  let d:=if r=2 then q *ₙ q else Nat.pow q s *ₙ x
  let t:=a *ₙ x *ₙ d +ₙ s *ₙ x *ₙ (c -ₙ d)
  let lo:=c *ₙ q *ₙ 10000 *ₙ 9999 +ₙ t *ₙ 32
  let hi:=c *ₙ 134217728 *ₙ 10000 *ₙ 9999 +ₙ t *ₙ 10000 *ₙ 10001
  let zn:=lo +ₙ (hi -ₙ lo)
  let zd:=d *ₙ q *ₙ 10000 *ₙ 9999
  run22 x zn zd b f
end
private theorem scaledTrial_eq (m r h x b f:Nat):scaledTrial m r h x b f=
    fastTrial x (Zn m r h x) (Zd m r h x) 22 b f:=by
  have mx (a b:Nat):Nat.add a (Nat.sub b a)=max a b:=add_tsub_eq_max
  simp only [scaledTrial,mx,run22_eq]
  rfl
private def normalizedCredit (m r h g:Nat) :=
  if r=2 then Nat.sub (plane.getD m 0) (Nat.add (Nat.mul (Nat.sub g 2) 84121)
    (withIndex (Nat.sub m g) (fun i => plane.getD i 0)))
  else Nat.sub (envelope.getD m 0) (Nat.add (envelope.getD h 0)
    (withIndex (Nat.sub (Nat.add (Nat.sub m r) 1) h) (fun i => envelope.getD i 0)))
private def normalizedCost (m r g:Nat) :=
  Nat.add (Nat.add 172 m) (Nat.mul 32 (Nat.add (Nat.mul r 65536)
    (if r=2 then Nat.add (Nat.sub g 2) (Nat.mul 2 (Nat.sub (Nat.sub m g) 1))
     else Nat.mul r (Nat.sub (Nat.sub m r) 1))))
def ok (m r h g x:Nat) :=
  withIndex h fun h =>
  withIndex g fun g =>
  Nat.ble 2 x && Nat.ble (Nat.mul (Nat.sub m h) x) q &&
    Nat.ble (Nat.mul (Nat.add r 1) D)
        (scaledTrial m r h x (Nat.add (normalizedCredit m r h g) 1) (normalizedCost m r g))
private theorem ok_eq : ok=okSpec:=by
  funext m r h g x
  rw [ok,withIndex_eq,withIndex_eq,okSpec,scaledTrial_eq,fastTrial_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq]
  rfl
def digit (a j:Nat):=Nat.mod (Nat.shiftRight a (Nat.mul 27 j)) 134217728
def check (m r a n:Nat):Bool :=
  Nat.rec (motive:=fun _ => Bool) true (fun i previous =>
    let j:=if r=2 then Nat.add i 2 else Nat.add i ((m+r-2)/r)
    let h:=if r=2 then max (j-1) (m-j) else j
    previous && ok m r h (if r=2 then j else 0) (digit a i)) n
def length (m r:Nat):=if r=2 then m-2 else m-r+1-(m+r-2)/r
def ranks (f:Nat→Nat) (m:Nat):Nat→Bool
  | 0 => true
  | i+1 => ranks f m i && check m (i+2) (f (i+2)) (length m (i+2))
def valid (F:Nat→Nat→Nat) (m:Nat) :=
  ranks (F m) m (min 24 (m-1) - 1)
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumFee
end

-- ProjectedCrossingSumCap.lean
section
/- Adapted from the low-rank estimates in profile 111680622. -/

section SourceProjectedCrossingSumIndex
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
theorem rank_ok (f:Nat→Nat) {m r n:Nat} (hr:2≤r) (hn:r < n+2)
    (hv:ranks f m n=true):check m r (f r) (length m r)=true:=by
  induction n with
  | zero => lia
  | succ n ih =>
    rw [ranks,Bool.and_eq_true] at hv
    by_cases he:r=n+2
    · rw [he]
      exact hv.2
    exact ih (by lia) hv.1
theorem digit_ok {m r a n i:Nat} (hi:i < n) (hv:check m r a n=true) :
    let j:=if r=2 then i+2 else i+(m+r-2)/r
    let h:=if r=2 then max (j-1) (m-j) else j
    ok m r h (if r=2 then j else 0) (digit a i)=true:=by
  induction n with
  | zero => lia
  | succ n ih =>
    simp only [check,Bool.and_eq_true] at hv
    by_cases he:i=n
    · subst i
      exact hv.2
    exact ih (by lia) hv.1
def tilt (F:Nat→Nat→Nat) (m r h g:Nat):Nat :=
  digit (F m r) (if r=2 then g-2 else h-(m+r-2)/r)
def dimensions (m r h g:Nat):Prop :=
  2≤r∧r≤24∧r < m∧m≤37∧(m+r-2)/r≤h∧h≤m-r ∧
    (if r=2 then 2≤g∧g < m∧h=max (g-1) (m-g) else g=0)
theorem index_ok (F:Nat→Nat→Nat) (hv : ∀ m≤37,valid F m=true)
    {m r h g:Nat} (hs:dimensions m r h g):ok m r h g (tilt F m r h g)=true:=by
  obtain ⟨hr,hr',hm,hm',hl,hu,hg⟩:=hs
  have he:=rank_ok (F m) hr (show r < min 24 (m-1) - 1 + 2 by lia) (hv m hm')
  by_cases h₂:r=2
  · rw [ite_eq_left h₂] at hg
    have ht:g-2 < length m r:=by rw [length,ite_eq_left h₂]; lia
    have ha:=digit_ok ht he
    simp only [ite_eq_left h₂] at ha
    rw [Nat.sub_add_cancel hg.1,← hg.2.2] at ha
    rw [tilt,ite_eq_left h₂]
    exact ha
  · rw [ite_eq_right h₂] at hg
    have ht:h-(m+r-2)/r < length m r:=by rw [length,ite_eq_right h₂]; lia
    have ha:=digit_ok ht he
    simp only [ite_eq_right h₂] at ha
    rw [Nat.sub_add_cancel hl] at ha
    rw [tilt,ite_eq_right h₂,hg]
    exact ha
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumIndex
section SourceProjectedCrossingSumCap
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000
def E (i:Nat):=envelope.getD (i+1) 0
private theorem allBelow {n : Nat} {p : Nat → Bool}
    (h : Nat.rec (motive := fun _ => Bool) true (fun i b => b && p i) n = true)
    {i : Nat} (hi : i < n) : p i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|rfl
    · exact ih hx hl
    · exact hy
private theorem add_E : ∀ i j:Fin 37,i.val + j.val≤36 →
    E i + E j≤E (i.val + j.val):=by
  let p := fun i j => Nat.ble (Nat.add (E i) (E j)) (withIndex (Nat.add i j) E)
  let row := fun i => Nat.rec (motive := fun _ => Bool) true
    (fun j b => b && p i j) (Nat.sub 37 i)
  have h : Nat.rec (motive := fun _ => Bool) true (fun i b => b && row i) 37 = true := by
    decide +kernel
  intro i j hij
  have hi := allBelow (n := 37) (p := row) h i.isLt
  exact Nat.ble_eq.mp (allBelow (n := Nat.sub 37 i.val) (p := p i.val) hi (i := j.val) (by lia))
private theorem table : ∀ i:Fin 38,
    cap 2 i=plane.getD i 0∧cap 3 i=envelope.getD i 0:=by decide +kernel
theorem cap_table {r i:Nat} (hi:i≤37) (hr:3≤r) :
    cap r i=envelope.getD i 0:=by
  have he:cap r i=cap 3 i:=by
    simp only [cap,hr,show 2≤r by lia,show 2≤3 by decide,le_refl,ite_true]
  rw [he]
  exact (table ⟨i,by lia⟩).2
theorem cap_upper {r i:Nat} (hi:i≤37) (hp:0 < i) :
    cap r i≤E (i-1):=by
  rw [E,Nat.sub_add_cancel hp,← cap_table hi (le_max_right r 3)]
  exact cap_mono (le_max_left _ _) _
variable {k:Nat}
theorem sum_caps (p:Fin k→Nat) (hp : ∀ i,0 < p i) (hs:(∑ i,p i)≤36)
    (S:Finset (Fin k)) :
    (∑ i∈S,cap (i.val+1) (p i))≤E (∑ i∈S,(p i - 1)):=by
  have ht (A:Finset (Fin k)):(∑ i∈A,(p i - 1))≤36:=by
    refine le_trans (sum_le_sum fun i _ => Nat.sub_le (p i) 1) ?_
    exact (sum_le_sum_of_subset (subset_univ A)).trans hs
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Nat.zero_le _
  | @insert i S hi ih =>
    have hb:=ht (insert i S)
    rw [sum_insert hi] at hb
    rw [sum_insert hi,sum_insert hi]
    apply (Nat.add_le_add (cap_upper (by lia:p i≤37) (hp i)) ih).trans
    exact add_E ⟨p i-1,by lia⟩ ⟨(∑ j∈S,(p j-1)),by lia⟩ hb
theorem allowance_eq (p:Fin k→Nat) :
    allowance (List.ofFn p) =
      cap k ((∑ i,p i)+1) - ∑ i,cap (i.val+1) (p i):=by
  unfold allowance
  simp [List.sum_ofFn]
  congr 1
  exact Fintype.sum_equiv (finCongr (List.length_ofFn (f:=p))) _ _ (fun _ => rfl)
theorem credit_le (p:Fin k→Nat) (hl:2≤k) (hp : ∀ i,0 < p i)
    (hs:(∑ i,p i)≤36) (g:Nat)
    (hg:if k=2 then ∃ i:Fin k,i.val=0∧g=p i + 1 else g=0) :
    credit ((∑ i,p i)+1) k (univ.sup p) g≤allowance (List.ofFn p):=by
  rw [allowance_eq,credit]
  simp only [withIndex_eq]
  by_cases hk:k=2
  · subst k
    rw [ite_eq_left rfl] at hg ⊢
    obtain ⟨i,hi,rfl⟩:=hg
    have hm:cap 2 ((∑ i,p i)+1)=plane.getD ((∑ i,p i)+1) 0 :=
      (table ⟨_,by lia⟩).1
    rw [hm]
    apply Nat.sub_le_sub_left
    rw [Fin.sum_univ_two] at hs ⊢
    rw [show i=0 by exact Fin.ext hi,Fin.val_zero,Fin.val_one]
    have h₀:cap 1 (p 0)=(p 0-1)*84121:=by simp [cap]
    have h₁:cap 2 (p 1)=plane.getD (p 1) 0:=(table ⟨_,by lia⟩).1
    rw [h₀,h₁,Fin.sum_univ_two,show p 0+p 1+1-(p 0+1)=p 1 by lia]
    lia
  · rw [ite_eq_right hk,cap_table (by lia) (by lia:3≤k)]
    apply Nat.sub_le_sub_left
    obtain ⟨i,hi,he⟩:=exists_mem_eq_sup univ
      (show (univ:Finset (Fin k)).Nonempty from ⟨⟨0,by lia⟩,mem_univ _⟩) p
    have hu:=sum_caps p hp hs (univ.erase i)
    have hv:=sum_erase_add univ (fun j => p j-1) hi
    have hw:=extras_sum p hp
    have hx:(∑ j∈univ.erase i,(p j-1)) + 1=(∑ j,p j)+1-k+1-univ.sup p:=by
      have:=hp i
      lia
    have hy:=single_le_sum (s:=univ) (f:=p) (fun j _ => Nat.zero_le (p j)) hi
    rw [E,hx] at hu
    rw [← sum_erase_add _ _ hi,add_comm (∑ j∈univ.erase i,cap (j.val+1) (p j))]
    refine Nat.add_le_add ?_ hu
    rw [he]
    have hz:=cap_upper (r:=i.val+1) (by lia:p i≤37) (hp i)
    rwa [E,Nat.sub_add_cancel (hp i)] at hz
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumCap
end

-- ProjectedCrossingSumData.lean
section
/- Adapted from the low-rank estimates in profile 111680622. -/

section SourceProjectedCrossingSumData
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
def digits:List (List Nat):=[
  [],
  [0x0],
  [0x0,
   0x0],
  [0x0,
   0x0,
   0x39d34a6],
  [0x0,
   0x0,
   0x11fb925a3f7365,
   0x2cd1a8b],
  [0x0,
   0x0,
   0x690b2e8a60f9e1a42e54,
   0x1eb7c3c,
   0x250482e],
  [0x0,
   0x0,
   0x2983e803f6e8547edd4994c2129,
   0xbc0917944eb2a,
   0x1b16d89,
   0x1fd4413],
  [0x0,
   0x0,
   0x11340c119bd6ba2b68fc466f61391342dd,
   0x4c659d880a0708e8dbce,
   0xabb2bb136ba31,
   0x1864f72,
   0x1c2437d],
  [0x0,
   0x0,
   0x75b5950ada3f411fe43c23fc99056d2798eb6d6a,
   0x407b6e46ac1bd0bd49cc,
   0x4749fec7e5d3e8eafa04,
   0x9ed44e9274881,
   0x1652c2e,
   0x1965cbc],
  [0x0,
   0x0,
   0x337af204b2ba507b267b0d780b21ec9bd04b2c388cdee26,
   0x1bef7b22db59444fea5c0922135,
   0x1e89186355f9946193ab8b89b48,
   0x431ec187aaf9f8e813a4,
   0x947cf5918d80e,
   0x14b0d34,
   0x17499a8],
  [0x0,
   0x0,
   0x16e5960212d60435e02d85d51870baa36a1af03e8425b638b72f24,
   0xc563c51402f7022a27783e94f6874c060,
   0x1abedba2e479cc539c0289bf52b,
   0x1d1c9b43495ef06213738bbb7b7,
   0x3fad22876bef60e3419c,
   0x8c0d5e90c010c,
   0x136115a,
   0x159fef7],
  [0x0,
   0x0,
   0xa515960edc64217f80fc293287049d48c0a4cabe17f83f03b723f0a5181d,
   0xb0ea8f11d11301e99e8c36cf4b06536a5,
   0xbe8be914737b8249fe80439fb207fe7ac,
   0xcde72a170b1e42a8af8450756709b4a75,
   0x1bea37633880c46172ff0bc11c1,
   0x3cce6cc72fa6c8dde1b8,
   0x851802900d1fa,
   0x124f8d8,
   0x144a67d],
  [0x0,
   0x0,
   0x4b2bf286bc0930acdc58127523820da78041b510093a9f4159bc0035e1028965a7d,
   0x5034818808df80db7c86186792c2cb873853d964,
   0x55f2bc092b89b104fd5a1de33f038086a06b0d59,
   0xb8b3f0148856a259e2e8468505886b831,
   0xc70e2b16ca9c22ab8eb8519c4209e7a99,
   0x1ae78a8326db586053188bb0a96,
   0x3a668746f8b560d894e6,
   0x7f4f328f72d3d,
   0x116e70e,
   0x1334c2b],
  [0x0,
   0x0,
   0x2285fa8314ac784ebb84085dbf80ecfa5c1afd1483b3ed1085dcfe13af1b0314b8908a1a8f,
   0x24b3e983a939e863885f0b02042140ceec2556d3046cb10,
   0x272b8b8428c8a075bf890d6748e18f56542f511205b1509,
   0x53cc16894416810e00001f6bbe83b9071072a6c7,
   0x59db5d8a3a2f5130ab9e24187184579668878c00,
   0xc13c01167c2522a9ea885207040a00807,
   0x1a0cbf0315fcd05f05b28b96003,
   0x38609b46c7e800d3a58a,
   0x7a7a6a8eeea07,
   0x10b3f2f,
   0x1251014],
  [0x0,
   0x0,
   0xff7eb016b99c0242ad183d3f4106bf4540c3c23c187853835fa7907a7fae1215a6c2d740087fc20a,
   0x21da0c035d5e285b1e500a08990123015c21b03703f7c87,
   0x240168c3cef1c06b58f40c292be1685f342a7159851250b,
   0x265f27c43988287a83c30e2e64e1ab8c2c3315ef862e749,
   0x51f5d28948b55113188620657643dee76077e56c,
   0x57bb9e0a2788d1321e862492da046cd4188aa338,
   0xbc4b90162c3482a62340520bb58a0a60d,
   0x1953d5c30697e85db62e8b77bea,
   0x36aced469d4c38cf3491,
   0x766fb40e7e011,
   0x1018f06,
   0x11952e7],
  [0x0,
   0x0,
   0x76e3d70a8ba4210bb87c1c3de8831994b05994f20a5404c16655283199ad070f8ee10bbc942a2f5f876e692,
   0xfb673018ea06c2a07c1849c90e08538c40f5aeb01ccc0c036c323,
   0x10aa43a1c1c8c03158ce859176f0a44a0e134173c249da584676cc,
   0x11b4b381f14638381c0786776f80c204e4170ec882c5ef58564bd2,
   0x25b1628440c1987d79770eb48fa1bf601c35cdf4068a3cc,
   0x28336304a204308afeb3108479a1fc87883dcf6b0796221,
   0x55ef400a122411325d7c24d7df047a60e88cb336,
   0xb81fcd15e11462a18f6051dd240a0c15c,
   0x18b829a2f8f86c5c7c018b59aeb,
   0x353f734678a280cb4e92,
   0x730f638e1eb89,
   0xf981c7,
   0x10fa09e],
  [0x0,
   0x0,
   0x379bff84ebbd507c9af60d1b98016f330829501304beeb6097ddb414a82802de6d2068de280f93a38275ebe86f3ac4,
   0x7556990b994f4138360c22270a83d75bb070eeaa0d2f3bc18f66d82fceba,
   0x7c26b60d0d90e16d8220291b8f84b880308d150010b1a301ff85c03dd819,
   0x8390450e63ef219e4f9c2f93c3858dd720a83cd21422d8c26f36284c082f,
   0x1174bb01f6919c39b62386bcab80cc1098186c7002f3e3185c3746,
   0x251f43c44348987f63e80f129b21cdcee837d42a06cf8e0,
   0x278bcf049dc9808bd35b10bbfe2205e2d03f2d5f07c5b30,
   0x546d2589fd2b3132093224fece448351a88e20ab,
   0xb4a1da159dffc29cf6a4519a550a09de9,
   0x18361a02ed38a85b63ef0b3e068,
   0x340edec6599128c7f631,
   0x7041478dcee08,
   0xf2d788,
   0x107a333],
  [0x0,
   0x0,
   0x1a2088024ea8003a4b56061e1520aaedf4132d3e02323870416f3c08c8ea4132d6402abbfa061e2d20e931d024eb5906884ee,
   0x6e0de70adaeaa1237fbc1fce0203913290688e4a0c2a85016f36a02bc78d,
   0x3a1a0b86182270aa36a613170e822f8410411a3d07aceec0ea40801c327c836c65a,
   0x7ade7d0d67b22180df282c101d052078b09abc4812724ec2386a4845026e,
   0x821c2b0e9798c1abad8031c2d385ddd6f0b30932158cbcc29dc12851f3b9,
   0x113fd041f98ed03ad28f86ef4f70d3a240197913c317ab5060de1e,
   0x1253344221d50440599687abc940ec5d341cb1c4c382cce86ec945,
   0x27013fc49931388c546010e3d7220ce68440393587ea818,
   0x532e1009ea610131836225166b4489a6b88f2dfb,
   0xb1bf9f15649da298d0dc5156c50a06761,
   0x17cacea2e35b405a74e20b2614d,
   0x3313f2c63fbbc0c52975,
   0x6df2bb8d8ce65,
   0xed5f9b,
   0x10119f9],
  [0x0,
   0x0,
   0xc52cb0116194c1b64cc02de67904ffa0408f3728105bcf01e606603cc0ea082df3c11e711027fd8c05bce880db2afc22c407062992d,
   0x33d364051a23f088ba680ee28b41aa5c6030b07005a64860aa0058143345026c3b0,
   0x369f8785b7bac09f57a411d3fec2092d583c78b6071b9920d8347c19ee288322b8f,
   0x39a56906467eb0b3be201486748261a92047a8800883a8210568c01f9c3f03d9d7a,
   0x3ceb4986d0e7c0c74196171e8402b7a57052a78c09e9a84132db002561d48495dd1,
   0x80f09c0eb96d81b55c9433680b061ba090bb85fe16acd702c3273856bd71,
   0x11152a81fb6bb83ba43287161bb0d98fc41a4e988334678064a13c,
   0x122274a221ac0440d5af87c681f0f0af381d51cfc398a36871a849,
   0x26916004951ec88cb0111102df22127db84111318808612,
   0x522c4189dac8413109a025285e848eb6b8900821,
   0xaf6adb1535c1c29567cc511f0a0a03a8f,
   0x17740c02db588459b28b8b12a28,
   0x32490a462acd80c2e484,
   0x6c15528d5782a,
   0xe8f4ac,
   0xfbd3e7],
  [0x0,
   0x0,
   0x5d52a60836af00cec560159d48825965e0432ad207a7a300e2e0d81a9a79038b86c07a7b2010cae602596f105676c80ceca2020db9d85d5582,
   0x187e9042684b404065fb06ff4740c8024816ca1202a34f704f2bf2096187c11f26f0229bf9,
   0x19c6a242b17a884ae995085d3f40f3f8601c3d4d034f8560646b4c0c01bf817274b82cf7b0,
   0x1b283902f35ea0545710099c0c811cbf942161c783f48a507910920e973d81c56418376490,
   0x1ca5f8c332e3505d4de40acccbe144207826676184977be08dab1811321d0219d168421b2e,
   0x3c85c386e569d0cc59d217f50002d6aa4056e2140a7893c1455da827c01304e2c7b,
   0x8009780ed22b81bcd0ec34b446864d31b0c26b1e17991d02e20a385ab6ce,
   0x87a1560fe6b2c1e252cc39ab3806f338e0d7f4d21a6209c33e2460669f62,
   0x11fca242219838413bec87dc9f40f448961dd7e043ab01f074143e,
   0x263a5944921c788d0486111db0221749d041ca668822027,
   0x51633609cefa0130c40a253b2bc4936d6890ce6b,
   0xad98601511d18292ea4450fb810a02b03,
   0x17301482d52540591ede0b042b3,
   0x31a9c4861a7dc0c12323,
   0x6a9dec8d2db02,
   0xe57a1c,
   0xf7abb1],
  [0x0,
   0x0,
   0x2c4e2683e4ddb061e1b80a3727c11bbf301fa1d9039912e06a69e40c7322018e650035354007323740fd1228237883051baf60c3c84c1f27d28589f30,
   0x173a78024794c03ce22c069aa220bc6d78156d898279a3604a1e8208c2d4810b79c8202589,
   0xc34724145f3f4235aea03f0bc2072b5cc0d3ffcc18cc3d82ee5bd0597bf80ac121c14d2990289198,
   0xcd70d81648ac027bcca0484d320859f760fa14781d8f24038669c06c73e60d1fb881991a38321a27,
   0x1b0c600303c38057c3e80a2346612f933023e1e10447741083a6dc0fee5c81f09a783cd14a,
   0x1c8643833e72885fed890b389a61538b1c287dfc04ddc90096c03a125b28c23f7c5846dbb8,
   0x3c3d5886f56fb0d0633c18a1c782effff85a60290aefab4154e5c829bf730523e84,
   0x7f63920ee6ed61c2f16c35c73386768de0c836ec1860f0c2fc49485e1a51,
   0x86e2b20ff1c9e1e6c9d43a80c287144ec0dcab8e1b06138353c760696a6f,
   0x11e1280221df80419aaf07f049e0f7742e1e4dac03bb24387634de,
   0x25fac0c49082488d660611377b421bbce04273eb8839565,
   0x50cf7109c7555130cdce25535e049871f0919743,
   0xac3f9514f8fdc291775050f1f28a0467a,
   0x16fd9122d0b65c58baee0afaff0,
   0x3132c4860e9178bfe183,
   0x6984060d0ea2e,
   0xe2da22,
   0xf48514],
  [0x0,
   0x0,
   0x15177e01d9f9802e7a2d04d7fce08655e80ef39981b29ca0321e8405da22c0b0bcc81768a20321ee606ca8640ef3d4021961f04d81940b9edb01da08005460e0,
   0xb0bb0811524c01cdf7c03208c905914be0a1ce5c12a7f7022d91a041c47e07d35cc0f030b81cfd94,
   0x5cbea909a973010be2c41dcef48362490063e1540ba9080160170029e4e30505d1a09b315c12d819824cfe7,
   0x6171f00a8dd1812ca4f422215e03ef66c0759b680ddf38c1a68c1032a8c6061d4260be0ed017346382d8ff1,
   0xccfe8216cfc68296f9c04c710e08ec96c10d796020105d03d81a5076c6800e6c0301c2c350375103,
   0xd7df0218822942d370f05475d809f668812f780c24621804642810887f2210aa3a820b8930408eb1,
   0x1c732c4347d258620cff0b90dce16050582a3d5805191c909e77da1358edc25fccf04af28b,
   0x3c110e87035e70d3c8b619336283057a885d5ae90b55d54162487c2b79c5855c645,
   0x3f7e47077d6f80e42a5e1b5b1cc34d3f3866a1810c87b40189a0ec3089850603455,
   0x866a8f0ffec901eaf3903b41980731e920e0e0361b9857836713206be855,
   0x11cf974222b03841fbe4080308c0fa67f61eba4a83c9f3107827a1,
   0x25d18704908b588de2d411528b42202a004318dc884fcd0,
   0x506e5889c419b1313a3c257441049e3ef0927339,
   0xab5a0714eb62229124fc5106938a0970e,
   0x16db8122ce02e45887718af7574,
   0x30e1858606dba8bf1ca8,
   0x68c13c8cf9c11,
   0xe10468,
   0xf24af3],
  [0x0,
   0x0,
   0xa10cd80e1f188162115024da4f03fcb1e07170a80cdc6f817b10a02c2f320533f000a67e501617ba02f6288066e4e00e2e5381fe63a049b6740b10dbc1c3f1c050895a,
   0x5441c9083f96c0dbb5cc17c3a502a3fdc04ca00608d20e810729901efbe903adf54070b2700d925481a4d9b,
   0x5855d50930e7c0fe7d801c471083348da05e74780b020a814bc89827668504b6be409151f4119a3e0224be7,
   0x5cb4780a06fa611d3c5820550f83b8cbc06f0aae0d12d8018d73202f8ce805b9e4e0b18fa4159f4502a55b1,
   0x6164ad0ad295a13a10c82427710436ae807f00700f150281cdede837a07906bceb40d20c2419b4188328e7d,
   0x666e440b9ca3415636a027e28204b231808ec4d01114bb420e94803fc89d07c45e80f350c41de93e03b16b9,
   0xd7b3fe18d54f82e4f898573ec70a5c78413d594426377484a10e70904e8611a89e022bb8e0449cf4,
   0x1c6c6cc350230063ddef0bdc47e16b46942bbf75054c9510a531a61436ec827c27204e8b06,
   0x3c003c0710b7b0d6d08c19b3b7831861585ffb2b0bb016a16e22f42d0245058e984,
   0x3f696907880af0e6b0c81bc82cc35d815068e85c0cd65b0193fc9031e0b3062f185,
   0x8636f8100f26e1ef1c783bf94a074d9c90e4c7961c1f930378e1206e345d,
   0x11c7a342242af44266b08815fa80fd4c081f230f83d81eb87a02f1,
   0x25bdef449262c88e856e1170968224cfe443c1aa08667fb,
   0x503e1909c577813217e225a05544a53248936f0a,
   0xaae32614e91922920490513caa8a1249e,
   0x16c92d62cd05345885158af9643,
   0x30b43986033d28bed2ab,
   0x6850f80cee9d4,
   0xdfed23,
   0xf0edfd],
  [0x0,
   0x0,
   0x4d079706bf5a00a8ff541191df01e6086035f2c2061ba380b3c3d014ebea0275a6e04aa7a009d6a5814ec1302cf178061bbb80d7cf281e6139046495e0a904801afe5604d0a8a,
   0x5086f007dffba0d1868416a2aa02830f4048cb26085e1080f943601d4ccb037938a06a31040cc353018af0e,
   0x2a2bab0461ff307935c00d737a4185cb482cce310536b9a09ce3e01299608238997044568a0842a2c100ed001f5d35,
   0x2c35fa84c6bb0087b1d00f5c5601c40420349972062ecee0bba41016686e02b170d05355ca0a2003813c6a8026cbc6,
   0x2e658205263290953a2811276fc1ff07783c1218071f1760d9b6e41a2a9d8329afd06260100c024b4178f0682e6870,
   0x617b770b0942e144c96825cbf604716dc086d8be101a8d81ef7bb03be42d0746d4c0e366b01be1ad036ec56,
   0x66850f0bc941c15f258029478e84e4dc80959f8011fbb5022c79e8439c750840e501030f741fe50783f138a,
   0xd7e0f819200b82f428f859a6bc0ab4f60149715427d27384d69ee09733cc1289ed02484cd0483884,
   0x1c71dec3581b5865813d0c1f73c17504d02d170b857a7c00ab34c414fdcb8295991851c645,
   0x1e0540c38f3e306cd5900d14e30194d094312f7f86011790bc75f61733cdc2de2a005b16f0,
   0x3f72b987940280e9307c1c303e036cca586b088d0d1f89e19d9b90331f320657c03,
   0x8646c81023f301f37c983cb07587689a80e889fc1ca0f50389d9e87063c1,
   0x11c91e2226685442e07a0829f971003f361f8c1b83e630887bd85a,
   0x25bf8604962ad88f56041192f2a229dfb04474fa087e4c8,
   0x503d8e09cb997133729a25d99f04ad97509494f2,
   0xaad81314f247429425585196fe0a1f5c3,
   0x16c62062cdbb7c58b4af8b0154c,
   0x30a9b24603a438bf02db,
   0x68302b8cecf24,
   0xdf8c5f,
   0xf063be],
  [0x0,
   0x0,
   0x24eaf0833b1c2050d7ae08656740e801d019b8ed02e8a080557efc09efc8812a9e802359f6046b410095501813dfc202ac01005d15ac0cdcbb81d00f30432d260a1b4a019d9d1849d8d9,
   0x26900503c47c7064238a0ace740132a74022abaf03faed407668300de5f281a5266032365606064440ba1428169069,
   0x142d2b421845d039df12066a3320b9ab1c155087827a15e04a6d1e08cf46010ce2a82042b303e46c2078d35c0eb7f601ccf34,
   0x152205c247d75840b81207514060d70d7018fdb102eef18058e3600a9907014581a02745cf04c31d60948208122adf023b370,
   0x1627f88274c71047187b08298820f2d4701c80e1835fbd6066fb480c5b12c17da1682e46b905a31f60b08a9c15aeb982ac4a8,
   0x2e8126054232909a8f7611f670821bc9183fe596079e5140ea00dc1c3bb5836c6ed06ac3960d0f8d819aa600329fd5,
   0x30db24059c1190a6e7c81397cb8251c33046cbda087e9561065fc81fd0da03e02ec07960740ee84041d676503a34d8,
   0x66c3980bf1c04166f7302a7ed8051129509ba4a412c7888246f97047044a08b00e8111275021ac84042a8a7,
   0xd865cc1967ca0301f8f85bcffa0b0441c1544a482943d90506e0509d6dae1355c2426232184b7e6c,
   0x1c837b436036a8670db90c5da6217df9082e51ff05a48a30b0b77615b43402acf46054be1e,
   0x1e17e54396b0e86e3d9f0d4d58619cf560324e9706277f60c17fae17da9c42f381a05dcbe8,
   0x3f9a1707a1df50ebc4a61c976c837baab06d15020d65ad41a6cc64344edd867e790,
   0x8699a1103dffa1f83f083d6dc48783d120ec47161d2098c39a8388728772,
   0x11d3f742297c94436d8b083fb331035a261ff8be03f497207db604,
   0x25d61dc49c0220905b6411bab8e22f81c04538428897e9f,
   0x506c3b89d6aba13554ec2621d9c4b7ae4095ed9e,
   0xab3776150723829796745218218a31076,
   0x16d22002d028645917648b0f5d9,
   0x30c15206080c80bfadd9,
   0x685d298cf4a03,
   0xdfdd8b,
   0xf0a5f8],
  [0x0,
   0x0,
   0x11b9e8418ccfe826c022040550a06efe940c4b00016378f028c45404bb75808e07e810ca7f01ffcee0432a3c08e090012ee0e028c4f4058dff00c4b4881bc063040570209b05e018cdf1846ea9e,
   0x12809841ce5bd82ff5e1052baa2092927c108db281e5ecb038662e069c8500c8116817d1a402da796057fd740aa6b9014b8d2,
   0x9ac3c2100dba01bb1060310fb7058a7600a2a68012e0c78236855042f76407f8f940f47f981d73760390a5a06ef8700d8c7601a9186,
   0xa1f6f011764481ef056837e88006693640be7ddc1654a782a3c0e050738009a3408129316823f99a045fcf4088b84c10c19e820fa06,
   0xa9a87c12c9de021f42d03e4c6a073b2a20d9032419a736830dde505daa700b485a815da2a82a83490530c380a2da301407e80278e47,
   0x163c764282fe2849bd55088f3ce100e3b81e5e3c839d98b06ee2e40d5b6ec19ded5032549c06251d80c0cccc17b6e402ed463,
   0x1756a4c2ad3b084f8b6d09536b611a3d3c219ab50406a1107c266a0f075c01d3d0c0391df907001040dc6c841b346f035e610,
   0x310ab605b180a0aae3421434014267d18849c76a08e33ce1136ddc217daa0416cb20804b860fc7c141f296603dbcea,
   0x672a2f0c18b3016e1fd42b986685392130a11432137ff1825f01204a1cba09154e611e0350234cb9845ef9a,
   0xd9432c19b03b830f15005dd30f0b4d8fa15e4b302a985d85336160a32cdc141211c27a23984e85ac,
   0xe50ac41b466883449f8864ca530c33b0017bd7542e60a505af2100b2fb2c1616f982bc393056fb49,
   0x1e3822839ef8206fad890d853041a4e33c3363bf064c64d0c65322187a1f8307e510606187,
   0x3fdfb287b20d80ee826e1d00f0c38a94786f1cd10daab701afce6c3577b306a443b,
   0x872fe4105dfc81fd86a83e369887a00190f018b61da1d943ab4bf874ad5d,
   0x11e83a422d79d44411868857b8f106b15e206bbac403aee07fa7c8,
   0x2601cb44a406d0919ba411e8ddc235d8dc46103388b3f4e,
   0x50ca3f09e6df7137c8ec267a9d84c3b1209780d7,
   0xac016c1527fd029c684052c2a80a47a86,
   0x16ed2962d4533c59aec28b23bd0,
   0x30fb0046107ed8c0d5a9,
   0x68d7888d05aa7,
   0xe0df29,
   0xf1b22f],
  [0x0,
   0x0,
   0x88697e0beb5e0129bd581eddfc035354605e32a40aa12c0137bf002425d2043ba6007ff3b80f370e01e6e2a03ffa3c0877608121327026f88a0550b280bc69f81a9b6603dbdfa094e41417d7b184437c0,
   0x11c93fc1bc1c182e075404f536808c690c0fd78481d08c5035dbd4064e6780be99b816a99202b60e00537b600a170b8139917,
   0x94a9f60f686901a8dd102f007a054d92609b819412076e021c6a403fcd6a07960800e853f01bf1cb0360a22068f5fc0ccaef8190a25,
   0x4dbafe085f7c00ed23d41ac1a68310a1e05af8800aa6e08141f1f826478d049457e08d02c4110b090211a500408daa07e5a240f82be01e90a1,
   0xa2b75c1200c6c20809a83b92dc06e84440cf0e3818724982e821b05906180ab541814b527028387a04e6f1c099857412d88e0252319,
   0xaa786e133c9a02342e40416aec07a91280e78bf41b8854034b3e80656e020c426e017cfdd82e6f9a05ae40c0b2855815fc9602b7633,
   0x165895028f6b984c007908e67bc10d092c1ffdce83d3d65075dcd60e3ef641babb3835f61e0699f0a0cf7430198cd10328169,
   0x17751902b864f0518ead09a168c1252d742313c7843830708290720fd9b381ee91f03c80d9076d6380ea2cf41cee698395c98,
   0x314cbd85c628b0ae8df814c222c27bd5984c7cd5093ed2c11f55e82305aa8448d33086a52e10953d820c7a9840fdfe,
   0x67b9810c3fde0174f1002c9fc5055e4400a61e2c142ad5827548f04cfc2509735d8129f87424d011848fcdf,
   0xda7a9019fc0a431bfaf85fc23f0b934d2167c3502bd9e9855d5bf0a8980814c39f4290b7b05160dd,
   0xe65d601b910c035103a066a1e40c75e0c184d13c2f915405d6e5f0b81ce816bf03c2d1912859ad36,
   0x1e6633c3a84a60712f9d0dbdf741acd08c34761e8670b2d0cb0e1e191617431bcc8862e6d7,
   0x40440e87c4e8f0f17b341d6f6c8399e548712c690df043c1b8d64436a05c86c9f6d,
   0x880aaf108488c20371503f0f8087bdcf10f414aa1e278ec3bc909076e15a,
   0x12060ec23271b044cfb108728a810a56cc20e7790413c83881b7f5,
   0x2642e384ae58a8931c93121e43623d04b047010b88d2fa6,
   0x51585409fc6f613ad90026e57ac4d1d7a0995604,
   0xad378115553f82a2ad505399528a639f9,
   0x17177062da48605a7cd60b3ebe8,
   0x315725061d1178c27dcf,
   0x69a0110d20378,
   0xe2929a],
  [0x0,
   0x0,
   0x41b66105bce3a08f38e00ed6228198dc102d334605188d00954f90114bab0205f2003d16b007417500ddf5a01d05f003d17280817e00114bef025549a0518ab00b4d1f0198e8903b5a9408f3e5c16f486041b966,
   0x8900b00d5a66416204902619e204361fe07987ac0de85f019c5e90303bb605b03040acf06814a9e6027b73a04cb2c4094c190121a51,
   0x47859f07683160cc1414168eb8028af3204a7e7008a0c781025a301e77c8039e4f606eae0c0d4b9f019acf8031cc26060f5d40bd7950173816,
   0x4abd5e080b5920e3a33c19a94882efce6057140c0a2f794133826024854a045d1c0086318c10326e01f69f103d2a6e07786b00ea5b581ccf62,
   0x4e2bdd08a43fe0f966441c8b20834e63d06301480bad29416302b02a6b71051885409d74bc13162f82529ee0489f9408e64d811813d82288b8,
   0x51d5df0939fca10e58501f50ea03a9cfa06e9b960d230b4191db5830467905d3b2e0b4d32816016c82b009805450d60a5d7bc1472dd028752e,
   0xab814c13a1a6c24632b8441be208088820f443b41d304b0381ad106c5aac0d2290019936c831fad0061ff440c0c0e817c45082f05ce,
   0xb3e41814d753427032a849a08a08bed6810b8af420245983e13b0078679c0ea73341ca295038257306e6fb00d9df441af0f30357383,
   0x179c2342c32ca8536b6c09e8bc612f2798246bee04658210887174109af3420734b03fa0ac07d26f60f6e7901e87ff03c92dd,
   0x31a1b085dae260b20e981547a2428e83a84f028f099416012a6d44247331047787608c94581155730224b790440a5b,
   0x6872950c688ae17ba6b42d9d978581b630aae7b614ccd4428a62c04fb47309cc6e21354bc4263f0b04be141,
   0x6e07260d26a1219485a830d5d785ebb090b878be16883642c2e6e856e75b0ab729415335242a0fae053acbd,
   0xe8164c1be352c35dea18687fc30cb7f9018db3e830bd4c05fdeab0bd22ee17634482e668f85c4e96,
   0x1ea27783b2d68072cc6a0df8f481b4ea6c358baa06952e50cfc9ae19b1ad032f9db8656897,
   0x40c80107dac520f4be001de52183a9ed08734e6a0e37b4c1c2112c37ce9586f04b7,
   0x892be710b23e620a1a243ffc8887ddc980f84e2e1eb439c3cea380792dd6,
   0x122db84238767045ab2b88909e810e5ae0216e2a84252c3083efe5,
   0x2699ffc4bb1b3894e40d125bc602452390480ed088f57fd,
   0x5217cf0a17a1a13e905e27640f04e25a009b7486,
   0xaedcae158f7862aa7b4c549f2d0a85557,
   0x17515e82e219b85b84420b60be6,
   0x31d6a8c62de8e0c4ab68,
   0x6ab8bb8d4490a],
  [0x0,
   0x0,
   0x1fb35982c429a045006c07248dc0c4b0c815ba320272904047a66c084ac600f815101d3afc0377d68069f9b80d3f3d01bbedc03a768807c0c301095d5023d3f604e53fc0add6901896e6039268208a066416224683f69bc,
   0x420e03066f0e40aa73c81254c782064c703a604e06acb880c5ba40171af802b8dd2052ac6009de07012f1600248980046c5840899c6010c85b,
   0x22765c839105f06230f80ad84cc138b2b823c0fe042328807bc4840e94de01bada6034db0806578480c3b6f017b17a02e11da059e55c0affd4815997c,
   0x23fd6183dee9e06d72e80c53f14168dd1029c26804e141c0932ec4117624021587a040042007b79980ef2b001d10b9038b71a06f080c0da08901ad653,
   0x259e0e0427bf3077d30c0db3b64195ef602f704b0596d820a9c204144305826e61f04b07a6091553011a97882276d0043787e0847e34104ee882034c5,
   0x275a94846eef1081ca340f056341c167f834f39a06485280bff8881708ef02c6e8105610ca0a75a301468f7027f50704e76f209a87581312b4825c420,
   0x526acb096d09e1174a3420a46e83d8a78074d4b60df21141ac646033a5740640af00c288a017b9af02e72b005b36220b3a204162bf102be6c9,
   0x56626709ffc5812b32682341ce042efb307fd7fe0f575ac1d97d7039535306f78ce0d986681a9dca834448f066eff00cb48fc192850031f10c,
   0xb543f215304d027f3c504bdabe090e2321162fec218a39040f90107e584c0f68d541e2b2183b3e66074ad280e66b101c83ec8389b7f,
   0x17cc09c2cdfa0855340e0a2bf96138809825adb3048fdef08df13a114fe7821e4d30428f60083160a102e03420097e83f993c,
   0x320a2d05f04cb0b581bc15c89882a065b8516a0c09e530e134f80425ce9104a3ec009238de120c49823bc83846f12f,
   0x6956d30c93b8e1826f282e989a85a45e50af8e701569a7c29ec5585254570a2250c14036a427a0bd84eaace,
   0x6f00cb0d52c8619b49c031cd61060dab60bd049217213982d6c4f05975a10b0aba215dd1fc2b67168566072,
   0xea392c1c3eb5036b95f86a6dda0cfb53a196ace831ea698624ed70c2252e1806bc82fb20d05eeb6d,
   0x1eed7243bec760748b6a0e374361bd57c436a98706ba8190d49b921a4fa18343b17867f1ec,
   0x416cb707f3f340f858981e641503baf308758c4a0e824441cba76439077b0717e67,
   0x8a963710e7bb82119b2441017b08007610fcd6e41f4a2603e1cff87b9c5d,
   0x125f98a23f9be446a71a88b268b112cd662201e5c4382010865871,
   0x2707fdc4ca771096f84f12a246e24e53e8493d81091c08f,
   0x530aa70a38cb2142fb9027f81704f573a89de412,
   0xb0f56a15d75aa2b3ebd455d7b18aad3e9,
   0x179b94a2ebdf205cc8528b8a2c7,
   0x327af606433810c7654d],
  [0x0,
   0x0,
   0xf502dc155e208214a990371a4e05ec4ec0a7605012d70c022718403fb99c0770db00e03c101a944e032b5e006141d80cad8401a94820380fa80770f800feeb5022724e04b5e340a7657017b20c0371c6a0853000155f1c03d43c4,
   0x3fc88906357140a461f011aa8f81f32330382cec066affc0bdf6e0162dc9029c4f404f35b80971c48121ca4022e54004383440831cc80ff825,
   0x10a11081b846b82f51330538e6e09676981130ba01fcd1403b67f206fe1200d42a00194c01030833e05d77a00b4d4d815f2e102ac5e00539f240a3f8601426d2,
   0x115b2201dd8a6034b52f05eead80ad83d414100c0257aad0469618085dc2c0ff5f401e9bde03af92e07218c80dd94a01afcf5034c31c06775840cb704819119f,
   0x1221444200507839aa720696c540c30b1416c60a82ae46805157f409b30181299e9823d6d704556fe086a98c1066da82010e003ee07e07ba3b40f3c4d01e1d75,
   0x12f47d42223de03e6b380737d120d7c4401966610302c0c05be8020b0436c1539e1829116704fc20809b6ef412fe128253def0493b58090628c11d656023581e,
   0x27abde04889c008638c00fac83c1d860b837fedd06ad6480cce7e018ad1082fbe7b05cb9b40b4b5201614bc82b4c6e05524580a7de2414bd0402917b9,
   0x531b6a099ca9211f5e1821d5340402c0f07a717c0ead8cc1c485e036b95106a489c0cf225c194f7c831a1bc06198a60c06c8017c5a502f1a9b,
   0x57228f0a2d468132bffc245dc3845645f08519a81007a781f045d83c3e03075684a0e58bf41c2209837524106d12e20d799a41ab356035085a,
   0xb6e6ac158967028dace04df6050958b161202cd022d9f8043b0fb083ed90101f0d81f9d0183e2a6b07a91b00f246c01e011383b9826,
   0x180526c2d919d056f63b0a6d12414179c826e15104b84b70932fa611fc7302345490455bb9088c04e10e4f682179db8427d6e,
   0x3287008606e3d0b8fd9616483ac2b1e93053c14f0a33e5413f2dec271eaa84ced9e097ad6812bd09c252146049bf53,
   0x35340706611da0c4b7e617cb2102e37c605a15620b0234e1596a1c2a741a053b47a0a574f4147d9c828b2c985105eb,
   0x702c490d8336e1a26a6c32cc8506303d70c19aec17bac8c2eaa2705c022d0b5ded61685fac2cbc500590f6a,
   0xeccab81ca48e837a42486c74cb0d411e419fe3f4331dca864c9500c738be18ac11c3100db0618e60,
   0x1f47d0c3cc46d87673830e79e3e1c63b9037d45386e145a0d997541af26f435857b86a8ce1,
   0x4233bb0810c650fc583a1eee2e83cd399877eecb0ed11501d5be203a4fc48741605,
   0x8c4d261125aa221a0e7442220d0826553101bfba1feb8383f65db07e3601,
   0x129c30a247f83447c6cc88d85f3117be3622a4bdc44ce85088fa4e,
   0x278e0444dc9b6099602812f2b52258b5804a913f09471cf,
   0x5433800a6051614828de28a37f450b6510a0acf8,
   0xb387bc162dc422bf1d345746e30adbdfb,
   0x17f6ef02f7b70c5e4d178bbb8fd],
  [0x0,
   0x0,
   0x7680400a5439c10156301a9acc02dba22050b4dc0913f9010959401ea8e20393bd006bb5400cc17c018507602e965c05d2ce80c284d0198338035db5807279980f54c30212bfc048a1e00a16ef816dde603537ba080b0c414a97083b4330,
   0x1ed59b02fff0404f5f9c08865e80f0b3001b121503172c805b67f80aa9d401410c802604ae048764808ad46010b35602046ca03e9cd0079e0000edf99,
   0x1011c441a933782dab0b050974209105b4108e8101e9b02039208a06b7f740cbad6018434702e7c2605978700acea7814f6f5028ceb404fae4409c0a0813268b,
   0x861a000e67698196b9282dbee005390b609a7a8c1205a7821e9e4040420807a7a040eaa7e81c3a700368e60069d5300ce00c81923e50313b78060ad040be5470177a1d,
   0x8c00f60f719d81bcb5c832c6bd05ddec80af3a8c149c178270d3f04a6f7c08e9dcc11281882128a8040534607d35d80f47d301dec9b03ac2f2073afc00e451381c3aa9,
   0x124956420e9d383c21ff06f2cde0cf8b6818697102e421a0582cca0a8f25014531e827485f04c34e40945704121a7f02373ec0459e480890fb810e80d02171ee,
   0x131ff5422f1bf0409c7b078a0500e306f41ae37b833418706236520bd0c8c16d65802c4de60563dfe0a86744149cb882879ee04fb03c09d45e01371fe0268e19,
   0x280a5004a0a4a08a3d8810432241ed19f83ac03d070940c0d8b5ec1a2dfe032ca33062de780c1102417a17c82e678a05b5c3a0b44f30164b2702c33d9,
   0x29f47584e573409376ae1177a8c214cf083fd03f07ad82e0ed73881ccae50380cc006d73920d65a1c1a4ef0033cbbc06639aa0ca3a4c190f79831cc70,
   0x5802780a5ad5a13a0500256b1d847b54d08a0c6610ad988205bbc03efe2d07b031a0f0e9dc1d919803a3722072e5460e34b301c2aad037f89b,
   0xb8cf5615e4f2429becf050013409a0714129bff0241b440464a9e089449210cd65c20ff15040f6e708037720fda59c1f6eb683e75ec,
   0x1847e8c2e4c86058bc9e0aad8f414a472c280d6d04df9c209846fe12a3d14249b05048122808e3e38119655822df080454b38,
   0x331927061f0f50bc943816c927c2c368105613f50a81ab21493e0428695604f90a209d08de136a898267f5e84c7fee,
   0x35d442867a6610c8643a184d9702f512c05c68c50b4fe1416372982bbd6505654080aac82a1529e782a0e14853bffd,
   0x718c320db89aa1aa04c033d7778653f8d0c64eee185758c2fecf285e970d0bb205c17306a42e146685bc3be,
   0xefd0da1d1633438a25f86e9c760d8a6a81a97d00345c11867578a0cc70be1955ad03257cf8644120,
   0x1fb26b43db7f98788b600ec1c881cfb698391060070a0920decf321b9c65036ddb006d42d5,
   0x431efd083196e100ca441f854d43e101307a7e610f253e41e0790c3babf8076d4ae,
   0x8e5529116cc522238f84436206884fe7f1071990209a7e040c93708103b8,
   0x12e4240251a498490dd70902fe811d3dcc2358d68463cb108bde65,
   0x282d8b44f1bf389c2339134e1662646a884c0e7109774b6,
   0x5595b90a8eae414e28be29687385247630a3d865,
   0xb69b5c1693c342cc334c58f16a8b11d1b],
  [0x0,
   0x0,
   0x39613304ffb9c07c79fc0cdc9781617d3026f81c046167807ff4400ec62501b8f14033d2bc0621e880badf20165bd802aff800596fb80bae0901887ea033d38406e3e680ec67c01ffdea046189c09be5c81618ab033748807c7fb413ffe60396447,
   0xeec7e41737c48265fff041e7f60743b500d1053817d8c702c0cda052296409a7cb0124791022cfac042a2e008023780f769201df76603a4484071a5c00de4c0,
   0x7c61620cd950816113e826eb24045fd0c07fc26c0ec00781b830a033bafa061ef880ba81e016504102ae86a052d8bc0a08cc81382d70260e1604a6fa4091fcc011f098,
   0x40d74706f5e780c46cc41614180284e0004a748608ae0d810523b01ee66703ad8c6070a5c80d89e981a2413032a8d006281140c02068177cda02e10ae05a92880b281a81609d5,
   0x43a8fd07758480d6a648187df702d3f3c05466d609eb62412c7da823c481044785c083ab940fe3cc81ecb4503be0c2074ca280e471e01c00a10370ee006c833c0d65a081a8597,
   0x8d52da0fe34441d01fb83597df063fa0a0bc0274163fa782a5fc50511eb409c004012d3998247c72046f28608a61dc10eaf10212e2d0413d4408094440fdfdb81f6d2d,
   0x93b92810dbce01f265483a1cfb06d4a720cef18418a28402f298d05ab3620af241c1536f402940be050770609d6584134b3a825ef9b04ac492093b1d012463d8244118,
   0x1351b5c23b30f8429b4d07d45e20ed387c1c3d990361169067fc5a0c8cd1c1852d682f4caf05c42d00b47948161f7c82b7fc5055bb9c0a95afc14f45d029924c,
   0x143b45c25c02504701a0086780c10025a81ea6e683af428071d8c40dca7fc1ad196034501a06655140c8b5c418aa600309d2c06008240be1d5c1792ab02edcd3,
   0x2a6a5c84fc9970971bfe11fdd1422730284242a907ff64e0f805f41e255383acde407308640e19fb01bba40836a64206bf4760d5b83c1a7ff4834ae65,
   0x5903be0a89910141338c2670ef849f13b08ecdc6114ccfc21a505041a18808063d20fbd3981ef2b503cff5c0787ee20ee8c281d940f03acd21,
   0xbb019e1644c382aa4e8052080809e6efc1331bc8255468848d25408e75ae1176d98225732043af49085b4de108b3c420d2478413f98,
   0x1894d642f138605a8ff10aeeb2815313d0293790850683d09d4d8c1348c4c25eb7b04abd72093a50c1244c08243e368480cec,
   0x19e0e9831c9588602a8f0ba6cd616a97942c35fd0567e3c0a9a89214d9d642918fa8512fb80a0ba5213ede44279e7584eebce,
   0x368d7b86960c90cc4acc18d5ba430738d85eca990b9f07416da25c2d0adb058fad00b0282e15d7a682b6c128567f32,
   0x7323aa0df39f01b233d834f215067962d0cb320818f92843139428613d7b0c082c217dec102f740285e86bf,
   0xf352c21d94fe839b765870ec5b0dd83a81b399d435a99986a02660d1df281a05d2433bb790670ccf,
   0x202e4a83ec9f187ad9c20f0fe101d9e8ec3a61dc07355610e454be1c4fbe03848340701cd0,
   0x4430df0856c5e105bcb0202b5ac3f68ab87d43810f7fd641ebfb8c3d2090879c36a,
   0x90b3b811bddf822e3be444c564887db4c10cf5ca2159504424b9b0840ea7,
   0x13383c425cbe184a80348932ce21235dcc242075c47d12888f0e18,
   0x28e863c50a23409f4a2f13b58d827198ac4db9e889ad308,
   0x57357f8ac47231550e4a2a496dc540f858a770aa],
  [0x0,
   0x0,
   0x1bd059026c09803c47a00639a780aaffa812d71f021dd6403dc92c07211c80d4a2e018f91a02f3f6c059ea600abfe1014a7ac0294f6c055ff800b3d68017a006031f31006a53b00e429301ee578043bcfc096be701560d1031cf6c078950413614c837a3c9,
   0xe76528167d1b825268c03fc4ba07065c40ca013817083402a848204f3fd8094e7e8119b3002180cc04014a807b1ef80ed83901cbdc4037d4e806cc9400d48ff,
   0x3c3d4906383ec0aad1f412d175821d23f03db344071e6b40d44e0018ee9f02f2aaa059c1300abac18149d77027c4d004cff7809592a01236fd0239732045b960088ede810d896,
   0x3ec72606bc4780bdf7141556fb026ee9b047df84085f8cc0fbbc981dc3fd038a49a06c579c0d02a9019194d030986a05e666c0b7efb016767002c017a0566c040aa1dc014f9a5,
   0x4179f60736d940cf7b9017a8e402bae690516d2c09902781217bd8226e5f041dbf607e8b340f420381d8ad1039639006fd2880da7f681ac0e00348a700676c740cc08881935dc,
   0x44591e07ade4c0e031dc19df230303b0905aa2d60ab7c681465bd027046e04af8b2090a3441180df02200bf042418408176cc0fda2301f21ce03d483c078e5c40ef02b81d97ab,
   0x4768620824f100f09e7c1c09a5034b14e063b3a60bdc11c16afd302b98230541b4c0a2db2413c61282687d704b4a4809380dc121afb023a3d90464fa608b00e41135db8222941,
   0x9557d2113cb0020239483c67a80724d520d98df41a030b831fc6106071100babf2016acd502c2f70056575e0a9282014c376828df77050a29c09f6a2c13bcd38272d73,
   0x138a124246f5e8447c2208199d00f6b0541d7f39838af8c06d5f720d3cb3819b79b0321d50061edf80bfdd10178d1202e5c5505b765c0b4d22016635682c7042,
   0x1478a68267b6c848d44a08aa2e81093f501fdc3d83d79db0770c9a0e74c441c2bcc8370d0606bdb940d3d5881a10110336b0f065a77e0c9611818fb90831af2d,
   0x2af041851451709ab70e128076c238f460449e0d084e25a1022fd01f726e03d743e07867d40ec7b6c1d187d83966f70717c460e0d1601be3f60377799,
   0x5a284b0aba5cc14873242774da04c240509375da11e84b022e61c044339a085a0f01067514204abd83fb56e07df4500f985241ef47c83d8fd3,
   0xbd81e016aa6802b9152854142d0a2d76e13c6ab0268ab884b52b309395d2121dfd023aa6d0465d9108b1daa1139834223098843feba,
   0x18ec8f02fe97105c77bd0b318fe15c04b02a6484852d9de0a256cc13edbb0273b7e04d672809907bc12f2914259c1184acbd0,
   0x1a4139832ac6b062271d0bebc82173c16c2d6920058fae70aec5fe15812402a6d63053e1b90a62ca0149d88028ffac851b0bb,
   0x37615586b466e0d078fe19656e831a2f906143550bf0bcc1781ca02e60ec85bb1ba0b5a6d8168913c2cd1370594c71,
   0x74f6760e34f341bb124036201106a0fa10d054c619a2568329369063fe300c61798189333830df8e8616145,
   0xf759181e226243ae6988736bef0e2b8c01be5b80370aa006cd2860d795781abeb50353043869fa4d,
   0x20bcad43ffd6f87d65b90f652341e4f2f83bccfc8763b680ea398e1d0eb2839c98287323d2,
   0x456c3f0880bff10b3e9020e25c040e19f88046ea0fe1fb21f86a083eb22587ceb77,
   0x936f731219e9c23a343c46507908b04b811366e2222a54c43f1cb887606a,
   0x13996e626966544c2260896864312a319a24fe14c4990f00929388,
   0x29c0c1c5261320a2defd142a64a2806a204f990309e9799],
  [0x0,
   0x0,
   0xd7ef1812cb9881d3909030433e052d094091e97810620201ddf740371e44066ae580c0d2d016c90202b54b8052d2a809f04f01328a2027c164052d3480ad54d016c95c030359c066b0b00dc7ef01de05e0418a48091ef0814b5040304576074e9f412cc9a035fee0,
   0x703c2a0ae72241200a181ee2a403668c2061bb640b22ff8148bd402645c4047dd88087dca810259d01edc7003b3fbc07234b00dceec01accc20342bac065d7180c74f6,
   0x1d34bd83039a0052bcd2091c204105d2281dd5da0370b5406688f40c088e016bfda02b4286052ae7009ebcc0131f9d024fea0047cd1008bc5e0110d850215faa04178e4080bbf00fdaac,
   0x1e6c78834335505bf7940a5351812d3ae022bc60040b51c07982180e5b8701b4d7c0342f1c06430300c11f381759a102d51ce05839180ac37b81510b9029536e05141c00a01d5013c261,
   0x1fb7b1037e2ae064664a0b71384151ccb02754da049dc4a08ba51810990081fb97403ce8d807569600e324701b8dcb035a3be068b5b00cceda019207f03167f00615a880c03a1817c4de,
   0x21180403b75bb06c6ef00c816e0174c8202bc16e052bb3209d565c12cbe682416fb04591fc08697cc1053d181fc91703e0ca807970700ee3e681d473e039b156071ea840e15fa81bebb4,
   0x228f3803f07ca07451a60d8ba701970c18301acf05b7d740aee34414fcdb82875a504e46e6097efa4127ca302416e8046a21a08a929c1107990218ea304242980831740103d8b0204041,
   0x483e8b08556040f874f41d2aca83727bf068e7e40c88b2418115682e6627059c5740ae40901533e7029646d051036609ef07c13886a0267d7804c00400965cf412a0c7824fe18,
   0x972960119b33821129003e8b87076f81a0e370f01b4c15034a09a065d3620c5a84c180d2702ef46005be6dc0b44dfc1628ab02baa49056385c0aa950415220b029f792,
   0x9e4b62129603c2326d8842de4307fd82e0f5836c1d95bb8393e9e06f1fa40d85ae01a664a833abf406560c40c758f0188d438307ad505fea540be1fc41798f602ef227,
   0x14bdb9c273b2b84aa25208eb39c1120fc02106d803fe84007c0fe20f18dd41d79a7039b167071319c0de95d41b6a0583621db06b19600d44b241a59618346b91,
   0x2b8721852d0a309e5ae413024c424a767846ede7089b31e10c1de020b7ab8400a7207da69c0f715c01e6e9683c1783076e40c0ebab081d401883a312a,
   0x5b72610aedfac14fe47c287b8604e579009818e2128295024240c846be5708ace0a110f4cc219e6b84262a408357dc1045a4020506e0404990,
   0xc0554217174342c87b78562dfd0a75238145d17027c2db84dd50f098b78a12c51c024fd508490abc09083a211e7624238e07046bc00,
   0xca7e7c18687982f3d6905bb8f60b29d6e15cc4982aabb0053ba2d0a4a7421447b98280c0484f3bd809d0f86137e73426c83a84d4ab4,
   0x1aae5b833a45d064465c0c3470c17d51282ea77f05b8bc10b40846162cb782bc9d3856a3020abbc541550bc82a67de054836c,
   0x3851c106d5cce0d4fbf819fe86032e351863db0b0c460a418303002fc3d485e81480bb5534174051c2e41c805c3043,
   0x77090e0e7d51c1c4baf837651d86cb3bd0d5c7601a54f8033ff9f866e1b70cbf010194fea8325b5e8645bfa,
   0xfbee2a1ebff0c3c338487622db0e8560e1c9e35c38836a06fd0970dda5361b828a436ba9f06d127e,
   0x215f1044155e988036e30fc292a1f0f6ac3d56200795b930f08fb81ddb8c43b66348766118,
   0x46d48c08b0002111607e21ac804427f7788391e9104cdc2205ead040658c880568e,
   0x9690491281f882479d4048080c08e849811a80f0231017845c0ee88b035d,
   0x1408df4277c4644df97909a469a131ced025f47284b819589679e4],
  [0x0,
   0x0,
   0x68dfe0091ff180e2e5601768eb0282670046b4a407ef4400e75dd01aaa72031a5b805d2cf00b00d5014e948027f14c04ca2880939e401273d2026517c04fe3580a74c8016020a02e97740634de80d559a01cecaa03f7c7008d6ef814141a02ed414071788c1240e6834730d,
   0x367da6054a89808bb8fc0ef98c81a5e0b02f567205642c809f0df81281b7022bac40419d7c07cb0a80ee27401c8e5a03700b006a52400ce30001910ac030e2b805f95d00bb568,
   0x1c592b02ec9b30503bea08d471c0fda4981ce354035444a0632a980ba18d015f998029c28604fc2a00990540126bd10239bc60450e1c0865088105f59020034003ebddc07b3d900f2957,
   0xec25d0194fd182c92940500732091d74c10cede81f4af203ab9fa06ef5180d2dcb8192c030304b2205d057c0b3d0b015cb7d02a6468052ae140a1a9d013cd87026e5de04c90e4097032012a69d,
   0xf617101b1649030a345058a48c0a377941305b0823b350043748a08032400f4ddb01d5cd00388f0e06d556c0d4095819c6e0032465a0624d980c0aac017a73702e8f0e05bd43c0b576701673f2,
   0x100a9601cce998348182060d5a40b44e8c1526ab027f77904bf584091184011663e0218428040cac407da86c0f46bd01dcb9903a42980722fec0e04c281b98290366ce606b8cd40d4ebb01a646d,
   0x217d4803d0bf807098ba0d1ac5418990182e7b7e05858fe0a8c480143d34826fce404b5f480922e7411c598822a9d8043c7c6084d93c104f518201ad603f527207d21b00f7ba781eb4f8,
   0x22fd150408a7007832480e1a1741aa680832a825060c6060b9b1f0165bb782b39a6053d6240a3150c13e184826e02e04c327e095ad9c126a298245215047c63408e1860119d03022fe11,
   0x492d450884b140ffdebc1e397a039745906dc4360d2a364195cdc831092c05f1c240b90490168e4082c1b6605673d60a9d37414e4cb82935ed051702c0a13a7813fc2b827b455,
   0x4c987808fcf7610fd2d0204c1283db5290766c0a0e428401b92298357a9206809460caefb818cd8d8309dc905f80c00bbffac172cfc02dcc8905aabf40b3d3ec16544202c6fcb,
   0xa081aa12f68c0240d8f844e377084360c0febcf81ec8d883bb6f90742bfc0e29da41bb2a38364ab606aa76e0d1f3f419e1e983325fc06543540c8d59418f003031a0b0,
   0x150b0082802c084c74eb092bef011ac284222c360424a3b080f7fa0fb96501ec03383c47110766a480e91be81cbcc9838ca760706f460defdec1bb05d0371a69,
   0x2c302285472250a2175e138591825c0298493bf208e7c14115f6b421f9ca04299d1082d70210192801fc0f003ec08907c3cce0f666c81e988383ce357,
   0x5ce4a10b2519a157a4142988fe050947509cc892131dea025634d0494a9b08ffca411b755822f2040450f6d088ba3810f2c8421abfb8430279,
   0xc381ce178ca742d8b6d0585cfa0abef6414f712829010685061dd09debbe136e51026540b84bbf16095f73e1296e4c24eea50497f83,
   0xcdfbac18e6598304fd685e02330b76a90166bdc02bf4740565b530aa02e214f5bcc296c2785202a60a2a754143263c28317d8501f01,
   0x1b294e834b3ed8668ece0c81ac618765282ff50a85e38d70b97fba16de9e82d326b0597bd40b179e6160990c2bdb278576c19,
   0x39610906fa9c30d9e1261aa2d4c34386f06699b30c9ff4c18e76883137bf86171de0c1441617ff7bc2fc1fc85f3319,
   0x7960b80ecd85c1cf4a6038c50986f8a7e0db9a561b1327435822b069f0b00d21d841a1712c33ebcf0677f9b,
   0x1011e2c1f6f6b03da1fe079193e0ee6c7a1d654243a186587305930e420801c53998385f1d8705e8f,
   0x221736042d74808355a310294901fe18643f01ef07cbf5c0f76a6c1eb8b4c3d2325879de5f,
   0x486dd908e5139118351a228c33044472b0872e9f10c1c1a214a760423ffd8840f25,
   0x9a1fa612f74bc256a09c49f17a89265e71225a3c240d69c47beae08f02e0],
  [0x0,
   0x0,
   0x32fafd046f17e06e35b40b5db00137c2c0224c3a03d8d880701eb80cea5d018089002d144c05520380a1ae20134a12024fc140473170089873011cc6e024fc5c04d29280a1b09015487602d155406024d00ceac201c08a603d8fe408936b0137d1002d790206e3b9c11bd64032fe1c,
   0x34f59a0523f22087af440e891d019950b02de7ee0539c3009a163011eb420219b9403f756c07884d80e60aa01b90b60350ee00667d480c69be018200a02f03b005bd9500b3db4,
   0xdc551416b7fa026f11d04489c007afda80e002f819cd7903002be05a0c0c0aa07b0142eb4026860e049dc0808e2a981129da02142a4040a47807df9280f61b001e1eac03b1bc00743c400e5054,
   0x72abbe0c49280159fe6826ceb9046afc4082472c0f26ad01c6af7035a94a065ea700c289f0174fce02cdf30056ad980a7f8c0146766027c34e04daec40981e0012a85c024b0a60484a8808eb3a811a31e,
   0x77741a0d2468c17964c82af76904f31b20935eec1146d9020a00b03df73807649280e2cbb81b4901034b52606624b00c68670182e3d02f3db605c82040b58b4816501b02bf6be056c8d40ab9e38153f67,
   0x7c89720df89a01973c782eeaa405750040a3c9201354ef824b81c046189e086679c102ba281f3ceb03c89da075aa440e550301c0030036d50606b9b9c0d39cf81a0f3b0337112065ba3c0c983e818fdad,
   0x103e4781d984b0368ed70658abe0be7e08167c4a02ab6450518a6809c5b3012cff082457bf0466f0e088e6e810acf5820947e03fccfc07d35ec0f63b881e52b503bdbc80765f6c0ea7d501d148e,
   0x10f6b2c1f469603a371206d38740ce4ab4187e2702ec2f1059abcc0aca18814d838828663404e86c20990ba012b0530249938047d3ac08d40c011652e02256c6043e840086855c10aec68212814,
   0x2376d784204aa07bdf260e9fbc81bc8598350bbe065ba620c3da4c17a64f02dd66905919b20ada8b81534de82987b005181be0a04ab813bd79826f7e304d1008098a88012ee9e025a093,
   0x4a362908b424410712641f3d2c03ba639072661e0dc42741a991f8338df606437900c3551417da9602eb73305baf9c0b4503c1634c482bd63a056b0f20abbbac154c3b82a5440,
   0x4db90f092d6ca117029c214cc003fde5b07afa460ed9f0c1cc98d837f64a06d14420d523241a16bd0333441064b3b40c66e4c187b970306ad305fe9fe0be51ec17a42802f0fc4,
   0xa2f784135aec024f6a8046e68908886b2107d09c1ff65303e22fd0791e780ecaba81cf85e038dc5406fd4280dc5bf81b304d035c4dc06a84340d35be41a413603443a3,
   0x156110428d50f84e53c3096d6441237c4c235103044a922085d75410589f82003e383ed6b507b969c0f3891c1e0c7303b6ceb075b9020e998ac1d0460839c360,
   0x2cec9b8562efc0a5fa56140c3bc26ddb384b90b30934e6e11fdc90233d0a0452abe088098c10c123c21138d84169f5081963210123a01ff10e03f95c0,
   0x5e821c0b6060815fcc042aa0e9052e2790a194f213bc51c26a7f184be08a0953cea12616c824497f047c3a808e2afc11a1ae8230afe045c237,
   0x6387450c05f24174fd142d541b0585ef60acb46e1524964298089051a1300a0dcce13d949c27414204dc41909a4ff6132b2a826288184c1441,
   0xd1e41a196fb6c31765d8606f400bc789c1712e682d4b2705916c70af90ac15a9c802ad7fb854e0420a86bdc14ebd6429a5a705308f6,
   0x1bb33c035de0a869071d0cd46221921bc43155ac0610a230bf3c861798e1c2eab3f85c745c0b775be16ca1142d5da105a72f1,
   0x3a91dc07233b00df36b41b543ec35a64686987710cff85419a98c832c0e80648bfb0c7849018c8b4831561a8625d7f,
   0x7c03aa0f267161dadf303a43e28729c4b0e1dee61bdf160371f7b86d340b0d8b1f01aeaee435956686ad537,
   0x106f7742032cac3f363c87c57ea0f50e341e3d30c3bce488767b010eb1a861d344bc3a2296073e830,
   0x22e7328448604086cb5f109a7d820c800840d57c88071080fede601fa8c783f059107da625,
   0x4a3cf589209cd11fd18023842a0463e4108b28431142162224cd4c44473188820ba],
  [0x0,
   0x0,
   0x18cd7c02280b0035944a0585ffc09770d010a73901ddf9403663b006432200ba5a4015d5b2029359804e39980953c3011df6a02261cc0425fc8084bfd0113100023bf2c04a9f1809c75e0149b3c02bac7c05d2fc80c86ac01b32d603bc18c0853fa012ef0202c324606b2e8411415e0319e1b,
   0x19c1ec027fca2041f100070fad40c6c1401647ed0288fe404ab76408af3b810479401eb90403a509806f3e680d526b019a04603177cc05fcbb80ba0cb016a4c802c34040567ce00a995a,
   0x6b1ffe0b0a9a012eb0e821482a03bb27c06cae100c831d817450302b9eea052525409c419812a155023b274044aad00848dd0100b1d01f28a203cad1807672780e7c0c01c66b2037cd1006dd8280d89f2,
   0x37bbb905f80240a8059c12d65b8224bb003f2d7c07580080dc45b819fb70031519a05e15f40b447d815acbf029d766051074409d5f1013274f02563f0049288c08f72f0119d79022acec0446208087176010b523,
   0x3a098a0661ecc0b7332414d90582668460476f8e085ecc40fcc4081dfd0b039362006da0e00d2e4a01971f703146fc05fb50c0ba60e816bd7c02c7e860573ecc0ab6ad0151703029975e0522a180a296c0142413,
   0x3c7c3f06c85320c59bf416c15082a53a104f5b94095c95411c595821e809040f96207cff040f14f381d355f038bb1006e7aa40d7ada81a602e033b8060659dfc0c8099818a7f0030b57206062f00bf0a6817b3e0,
   0x7e2dd40e5ca541a76a60313a9505c4e420ae3cd414ac97027722904b97e00916e74118c59821fc7b04203340808ee80fafa881eb17b03c2fa007641540e8cb081cb194038af8c0702c1c0de54581b95b3,
   0x83b9e80f2bf5c1c39dd834ede9063eb000bdb4a0169fa202b5b910536b2a0a10e60137ef6025de6e049c05008ffc38119be702287aa043d8b60858fec10767b82085ff0405bf807f90240fd3b601f7791,
   0x113488420033a03c091c07157ac0d735b819aab7031316e05ea69e0b6c048161f8282af935053b20a0a3678013fc01827305504d0080097968012af55824e9e60490c28090c8cc11f6b8023b725,
   0x23fd4e043802707f728e0f202f81cdd8f83753c206a75a20cd8fdc18e2b8830577505e27680b7d434167ba382c16e5056a2080aa8cf01505c60298848052301e0a2e7001436368282f5e,
   0x25ad83847256b0871cba101dd3c1ee4a203b7299072cb200de5d381aff910349608066ac8e0c8ecb018a06b030640c05f44400bbe35817332a02de90f05aff880b4a5bc16729f82cb298,
   0x4ef886095fc5c11e464c224ca084201b507f776e0f6ed081dfb5c03a6653072077e0df27181b5a0f035bf34069d0240d0b0fc19c4d6032fea706513920c8a7cc18ef1f031a5ff,
   0xa5b1ac13c48d825e5dc848efe108cdbd4110e25c2122a80408b8507e087a0f6a6ec1e3ba203b68ea074f6ce0e6b0101c7c3e8385ef206fbbb80ddcfe81b902a036e22a,
   0x15c096029b4bb850459c09b08ce12c5d4024795d0470d3f08abe7010f89702148bc041683d080c62c0fdfc181f5cc883e10ab07b054a0f4388c1e590903c6da4,
   0x2dbe190580c4d0aa109614981282803cb84df3ee09839e2129eefc248555847c4ff08d4da0116b368226a348441b3d086ff0010bfee0214d5d0424fa6,
   0x604e5f0ba0760168755c2bc6bd05548eb0a68d14145fb6827f5d504e87d709a9e3a130f7b425a8aa04a86e1093b928125434424712b048902e,
   0x6581d30c4b2c417e3c202e8b4d85ae6320b1eb4c15cf8f82add3285465770a6772c148e63c28ae5d850a2ee0a014d413e4748279c0f84efc9d,
   0xd641341a0607832b44a863073c0c1d67e17c35402eb3b185bf46e0b560841665d982c537c857dca40ae6d0815acc7c2b28ae056107d,
   0x1c4d8083725e586bb6550d2d81c19d943c32cd6586407cf0c54f26185d95030387c85f94f70bdc09017945502ef37805da050,
   0x3be76007501ac0e50bf41c14c8037310386cacce0d65d181a78cd43463b7867d87e0ce2862199e35c330296865b85e,
   0x7ef92d0f891361e79b383be610075f2340e8a78a1cbb1bc38dc4c070b54f0dfc0741bcde20375cf186e666a,
   0x10d8ae8210c52440f4fb07fe8a10fc4f341f288a03daa3587a3b370f2a8161e273d03c0a43877b9d9,
   0x23d178446674188aa2bd11178dc21c5a1442d6690847bf5107027220aea38411339881c3f5],
  [0x0,
   0x0,
   0xc138a010cb2c01a11d002afbd2049a0ec0817e100e831001a68ea030a13805a67280a9655013f8b0025e3f80483f2808a5c4010a026020136c03e14700804e3010a0460229774048404009792c013f92602a5a7405a69e80c28b901a69ec03a0eb0081840012692502afe1e0684d3c10cc33830514d,
   0xc89a001374fe0201300036eebc060993c0ad30b813b26e024441004369b007e4eb80ee3ee01c3fa2035dbd806723980c6482017e86602e44c8059cd280aec0b0154e52029a7f80519da00a0399,
   0x342080055eeaa0932d98102d1b01d00b7034c6f20612ca80b4a2c815273b027e68604bb23c09052f0114619021356804010f807bfce00f0a5101d44b0039183806fa0c00dab5a01ad5c8034c7c0067feb80cd40e,
   0x3638d105ce0060a3564c124df10214f9e03d560c07205900d5a5d019302602fc95405b1cf80ae7c9014f74702872cc04e4808097efb8127abd0240c800467b3008a17c010f1980215362041a9c80819950100346,
   0x1c38ef031a3a9059038e0a200dc12a523022a9ab040f3f207a87540e878581bb4340350e7206601700c4ccb817ce2402e3466059eac00af68a8156f51029ff5c05272fc0a22a9813f86b0276a6404debd809a4908131f38,
   0x3ace5406976b00bff5e8161845829145004cfb660913acc1138e4820d71603ee554078ed7c0e950781c3918036c7ec06a9c0c0cffa28196a48031cc0a061c3340c049c017ae1702ebcdc05c65a40b6f2c816acad,
   0x3d512706f9e940cd949817e41782cc66105479ce0a04afc131ac0024974d0465b08087bf6c106be301fe00603e08c007905700eca1201cfa5d038e42006fe6700dc7d081b32fb035c56a06a78040d321c01a34d0,
   0x3ffd99075defa0db30e419ad4803072a605befbc0af549014fd4d8285c1604de034096bc9812499d823977e0456ff4087c5b410a092820a4e5040359607e85200f9b8601edafd03d186407927ac0f09c501de894,
   0x85ae8c0f89ea41d208a836f6700684eb20c6efd017d12682dcc9c058604a0ab11ac14c151828654f04ecfe409a1b7812df820250ddc048e28a08f9dec11b78002306960455a6e089881c11122b021f397,
   0x11788c020c09a83dcf2e0754f920dfc1101aca3d83384f90636b640c074801759d282d7316058acd60ad6608153c76829b1d405203aa0a19bcc13efc18276a2104e0b4609ac45c1335db02634e2,
   0x1248b10228228841804c07cf1d20ef5ee41cc5c383786e806b7e820d0b05019634183188f5060dd980bdd0e8174b0802dd1a905a499a0b2368416054c02b9a6805678020abba1c1558a582a83c7,
   0x264efa848b8a008abaa0109ccbc1ff39903daa7c07762a00e7c91c1c32e4037059d06b99580d2daf019e024832e6650644d320c5fb601876b603070e606010360bec85c17b70c02f3b8c,
   0x5059400994b3c125bad8234fc684427c6083f4e210034d01f2bd683cd307076f3460e91b601c9b64038463606ee4de0dae4b81b0c488358f0406a367c0d2f0cc1a3887034392f,
   0xa8b5901434bbc26de7904b06de091450411a120c2251d7042f885082f9b6100ae581f803a83df7ed07a1e0c0f10d101dc94a83afb40074f7b80e84d041ce0458398307,
   0x162a59c2aa44e05250b709f646c13582b425a9088497e2d08fbc86119b2fc22927d0440313086079a10891c420b15d840bcc908062240fef9501fb1ca03f2013,
   0x2ea66505a0f410ae6668152ac6c2936018506cfa09d4d501344bd425d66904a7004092b204121936023c886846db9808c8590117150c22b0fb8451817,
   0x3126c505f303d0b8dc8c167eefc2be777055dfd50a84fae14a85c828a40685017d109e1b0e1389a0426b04404cb9c7098618c12f117825b9d904b3e29,
   0x67b5510c96bbe18832b42fd79805d94bb0b76c3e16835942c4ac88574a760ac5132154b4502a2abe0539fdb0a6153014a51d8291e428520226,
   0xdb1df81aaae54340d1f865d1950c793a0187f1e830321605efc640bb82b6172bfbc2de2c185afff90b4bb3016774242cbea80593dc0,
   0x1cf9b24388f0e06ea41b0d8e0be1a9efa43460718673a6d0cbc8e8192ee5031de7e062e6630c46bde186a8c430a10d060fcf6,
   0x3d65428781bb90eb71d61ce6a3438dd2907012f80dd40321b5782c3624e486b60da0d542861a825e834cc308694d38,
   0x8249c70ff68ee1f5a46c3db07487996340f008801da9c6c3abdc18747ed10e75dcc1cc28743947a38723d9c,
   0x114ec5821fe99042e394083d65a10445c0202a1f83fb1d987e51a50fae01e1f2f4d03e1be707bdf13]]
def angles (m r:Nat):=(digits.getD m []).getD r 0
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumData
end

-- ProjectedCrossingSumFinish.lean
section
/- Adapted from the low-rank estimates in profile 111680622. -/



section SourceProjectedCrossingSumChecked
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
set_option maxRecDepth 4096
set_option maxHeartbeats 36000000
private theorem a : ∀ m:Fin 26,valid angles m.val=true:=by decide +kernel
private theorem batchBChecked : ∀ m:Fin 8,valid angles (m.val+26)=true:=by decide +kernel
private theorem c : ∀ m:Fin 4,valid angles (m.val+34)=true:=by decide +kernel
theorem checked {m:Nat} (hm:m≤37):valid angles m=true:=by
  by_cases ha:m < 26
  · exact a ⟨m,ha⟩
  by_cases hb:m < 34
  · exact (congrArg (valid angles) (Nat.sub_add_cancel (by lia:26≤m))).symm.trans
      (batchBChecked ⟨m-26,by lia⟩)
  exact (congrArg (valid angles) (Nat.sub_add_cancel (by lia:34≤m))).symm.trans
    (c ⟨m-34,by lia⟩)
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumChecked
section SourceProjectedCrossingSumBinom
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
open Finset
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
section Symmetric
variable {A:Type} [DecidableEq A] (w:A→Nat)
def sym (S:Finset A) (j:Nat) := ∑ T∈S.powersetCard j,∏ i∈T,w i
theorem sym_step {S:Finset A} {i:A} (hi:i∉S) (j:Nat) :
    sym w (insert i S) (j+1)=sym w S (j+1) + w i * sym w S j:=by
  have hn {T:Finset A} {n:Nat} (h:T∈S.powersetCard n):i∉T :=
    fun hx => hi ((mem_powersetCard.mp h).1 hx)
  have hu:(insert i S).powersetCard (j+1) =
      S.powersetCard (j+1)∪(S.powersetCard j).image (insert i):=by
    ext T
    rw [mem_union,mem_image,mem_powersetCard]
    constructor
    · rintro ⟨hs,hc⟩
      by_cases h:i∈T
      · refine Or.inr ⟨T.erase i,mem_powersetCard.mpr ⟨?_,?_⟩,insert_erase h⟩
        · intro x hx
          have hh:=mem_erase.mp hx
          exact (mem_insert.mp (hs hh.2)).resolve_left hh.1
        · rw [card_erase_of_mem h,hc,Nat.add_sub_cancel]
      · refine Or.inl (mem_powersetCard.mpr ⟨?_,hc⟩)
        intro x hx
        exact (mem_insert.mp (hs hx)).resolve_left (by rintro rfl; exact h hx)
    · rintro (h | ⟨U,h,rfl⟩)
      · obtain ⟨hs,hc⟩:=mem_powersetCard.mp h
        exact ⟨hs.trans (subset_insert _ _),hc⟩
      · exact ⟨insert_subset_insert _ (mem_powersetCard.mp h).1,
          by rw [card_insert_of_notMem (hn h),(mem_powersetCard.mp h).2]⟩
  have hd:Disjoint (S.powersetCard (j+1)) ((S.powersetCard j).image (insert i)):=by
    apply disjoint_left.mpr
    intro T ht hm
    obtain ⟨_,_,rfl⟩:=mem_image.mp hm
    exact hn ht (mem_insert_self _ _)
  have he:Set.InjOn (fun T:Finset A => insert i T) ↑(S.powersetCard j):=by
    intro T ht U hu e
    have h:=congrArg (fun s:Finset A => s.erase i) e
    simpa only [erase_insert (hn ht),erase_insert (hn hu)] using h
  rw [sym,hu,sum_union hd,sum_image he,sym,sym,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun T ht => prod_insert (hn ht))
theorem choose_add (s h j:Nat) :
    s.choose (j+1) + h * s.choose j≤(h+s).choose (j+1):=by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.succ_add,Nat.choose_succ_succ,Nat.succ_mul,← add_assoc,add_comm]
    exact Nat.add_le_add (Nat.choose_le_choose _ (Nat.le_add_left _ _)) ih
theorem sym_choose (S:Finset A) (j:Nat):sym w S j≤(∑ i∈S,w i).choose j:=by
  induction S using Finset.induction_on generalizing j with
  | empty => cases j <;> simp [sym]
  | @insert i S hi ih =>
    cases j with
    | zero => simp [sym]
    | succ j =>
      rw [sym_step w hi,sum_insert hi]
      exact (Nat.add_le_add (ih _) (Nat.mul_le_mul_left _ (ih j))).trans (choose_add _ _ j)
end Symmetric
def beta (s h j:Nat):=s.choose (j+1) + h * s.choose j
theorem beta_one (s h:Nat):beta s h 1=first s h:=by
  simp [beta,first,Nat.choose_two_right]
variable {k:Nat} (p:Fin k→Nat)
def weights:Option (Fin k)→Nat
  | none => 1
  | some i => p i
theorem mult_product (S:Parts k) :
    multiplicity p S = ∏ i∈S,weights p i:=by
  have he:=prod_ite_mem (univ:Parts k) S (weights p)
  rw [univ_inter,Fintype.prod_option] at he
  simpa [weights,multiplicity] using he
theorem coeff_bound (hp : ∀ i,0 < p i) (hl:2≤k)
    {m h:Nat} (hm:m=(∑ i,p i)+1) (hh:h=univ.sup p)
    {j:Nat} (hj:1≤j) (ht:j≤k) :
    coeff p j≤beta (m-h) h j:=by
  obtain ⟨i,hi,he⟩:=exists_mem_eq_sup univ
    (show (univ:Finset (Fin k)).Nonempty from ⟨⟨0,by lia⟩,mem_univ _⟩) p
  let V:=(univ:Parts k).erase (some i)
  have hs:=sum_erase_add univ (weights p) (mem_univ (some i))
  rw [Fintype.sum_option] at hs
  change (∑ u∈V,weights p u) + p i=1 + ∑ j,p j at hs
  have hv:(∑ u∈V,weights p u)=m-h:=by lia
  have hb:k≤m-h:=by
    have ht:=single_le_sum (s:=univ) (f:=fun j => p j-1) (fun j _ => Nat.zero_le _) hi
    have hu:=extras_sum p hp
    have:=hp i
    lia
  by_cases htop:j=k
  · rw [coeff,ite_eq_left (Or.inr htop),beta]
    apply le_trans _ (Nat.le_add_left _ _)
    exact Nat.mul_pos (by have:=hp i; lia) (Nat.choose_pos (ht.trans hb))
  have hu:coeff p j=sym (weights p) (insert (some i) V) (j+1):=by
    simp only [coeff,ite_eq_right (show ¬(j=0∨j=k) by lia),supports,
      ite_eq_right (show j≠0 by lia),sym,V,insert_erase (mem_univ _),mult_product]
  rw [hu,sym_step _ (notMem_erase _ _),beta,← hv,weights]
  have hi':p i=h:=by lia
  rw [hi']
  exact Nat.add_le_add (sym_choose _ _ _) (Nat.mul_le_mul_left _ (sym_choose _ _ _))
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumBinom
section SourceProjectedCrossingSumMoment
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
open Finset
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
def b (r s h j:Nat) :=
  if j=0∨r=2∧j=2 then 1 else beta s h j
def stop (r s:Nat):=if r=2 then 2 else s
def moment (f:Nat→Nat) (n:Nat) (x:ℝ≥0) (t:Nat) :=
  ∑ j∈Ico t (n+1),(f j:ℝ≥0) * factor x j t
theorem beta_step (s h i:Nat) :
    beta s h (i+1) * (i+1)≤beta s h i * s:=by
  rw [beta,beta,add_mul,add_mul,mul_assoc h,mul_assoc h]
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_left _ (Nat.le_succ (i+1))).trans
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  · rw [Nat.choose_succ_right_eq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
theorem b_step {r s h i:Nat} (hr:2≤r) (hs:r≤s) (hh:0 < h)
    (hi:1≤ i) (hn:i < stop r s) :
    b r s h (i+1) * (i+1)≤b r s h i * s:=by
  have he:b r s h i=beta s h i:=by
    rw [b,ite_eq_right]
    unfold stop at hn
    split at hn <;> lia
  rw [he]
  apply le_trans _ (beta_step _ _ _)
  apply Nat.mul_le_mul_right
  rw [b]
  split
  · rename_i hc
    have h₂:i+1=2:=by lia
    rw [h₂,beta]
    exact (Nat.mul_pos hh (Nat.choose_pos (show 2≤s by lia))).trans_le
      (Nat.le_add_left _ _)
  · exact le_rfl
theorem shift_factor (x:ℝ≥0) {i t:Nat} (_ht:t≤ i) :
    factor x (i+1) (t+1)=factor x i t * x * (i-t+1:Nat):=by
  rw [factor,factor,High.degree,High.degree,Nat.add_sub_add_right,pow_succ x,
    pow_succ _ t]
  ac_rfl
theorem upper_term {s i t:Nat} (f:Nat→Nat) (x:ℝ≥0) (ht:t≤ i)
    (hf:f (i+1)*(i+1)≤f i*s) :
    (f (i+1):ℝ≥0) * factor x (i+1) (t+1) ≤
      (s*x) * (f i * factor x i t):=by
  have h:(f (i+1):ℝ≥0) * (i-t+1:Nat)≤(f i:ℝ≥0) * s:=by
    exact_mod_cast (Nat.mul_le_mul_left (f (i+1)) (show i-t+1≤ i+1 by lia)).trans hf
  rw [shift_factor x ht]
  calc
    _=((f (i+1):ℝ≥0)*(i-t+1:Nat)) * (x * factor x i t):=by ac_rfl
    _≤_:=(mul_le_mul_left h _).trans_eq (by ac_rfl)
theorem upper_sum {s n t a:Nat} (f:Nat→Nat) (x:ℝ≥0) (hta:t≤a)
    (hstep : ∀ i,a≤ i→i < n→f (i+1)*(i+1)≤f i*s) :
    (∑ j∈Ico (a+1) (n+1),(f j:ℝ≥0) * factor x j (t+1)) ≤
      (s*x) * ∑ j∈Ico a (n+1),(f j:ℝ≥0) * factor x j t:=by
  rw [← sum_Ico_add',mul_sum]
  have hsub:Ico a n ⊆ Ico a (n+1):=by
    intro i hi
    exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans (Nat.lt_succ_self _)⟩
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hn⟩:=mem_Ico.mp hi
  exact upper_term f x (hta.trans ha) (hstep i ha hn)
theorem moment_zero (f:Nat→Nat) (n:Nat) (x:ℝ≥0) (h:f 0=1) :
    moment f n x 0=1 + ∑ i∈Ico 1 (n+1),(f i:ℝ≥0) * x^i:=by
  rw [moment,sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  simp [factor,High.degree,h]
theorem moment_pos {n s:Nat} (f:Nat→Nat) (x:ℝ≥0) (hx:s*x≤1)
    (hn:1≤n) (hf:f 0=1)
    (hstep : ∀ i,1≤ i→i < n→f (i+1)*(i+1)≤f i*s)
    (t:Nat) :
    moment f n x (t+1)≤f 1*x + s*x*(moment f n x 0 - 1):=by
  induction t with
  | zero =>
    have he:moment f n x 0 - 1 = ∑ i∈Ico 1 (n+1),(f i:ℝ≥0) * factor x i 0:=by
      rw [moment_zero _ _ _ hf,add_tsub_cancel_left]
      simp [factor,High.degree]
    rw [he,moment,sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hn)]
    apply add_le_add
    · simp [factor,High.degree]
    · exact upper_sum f x (Nat.zero_le 1) hstep
  | succ t ih =>
    have h:=upper_sum (s:=s) (n:=n) f x (le_refl (t+1))
      (fun i hi => hstep i ((Nat.succ_pos t).trans_le hi))
    exact h.trans ((mul_le_of_le_one_left zero_le hx).trans ih)
variable {r:Nat}
theorem mass_le (p:Fin r→Nat) (hp : ∀ i,0 < p i) (hl:2≤r)
    {m h:Nat} (hm:m=(∑ i,p i)+1) (hh:h=univ.sup p)
    (hs:r≤m-h) (x:ℝ≥0) (t:Fin (r+1)) :
    mass p x t≤moment (b r (m-h) h) (stop r (m-h)) x t.val:=by
  have hn:r≤stop r (m-h):=by unfold stop; split <;> lia
  have hsub:Ico t.val (r+1) ⊆ Ico t.val (stop r (m-h)+1):=by
    intro i hi
    rw [mem_Ico] at hi ⊢
    lia
  refine le_trans ?_ (sum_le_sum_of_subset hsub)
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_left
  apply Nat.cast_le.mpr
  by_cases he:j=0∨r=2∧j=2
  · have hn:j=0∨j=r:=by lia
    rw [b,ite_eq_left he,coeff,ite_eq_left hn]
  rw [b,ite_eq_right he]
  exact coeff_bound p hp hl hm hh (by lia) (Nat.le_of_lt_succ (mem_Ico.mp hj).2)
end
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumMoment
section SourceProjectedCrossingSumPowers
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
private theorem split_pow (x n:Nat) :
    x^n=(x^(n/2))^2 * x^(n%2):=by
  rw [← pow_mul,← pow_add,Nat.div_add_mod' n 2]
theorem trial_bound (x zn zd n b f:Nat) :
    trial x zn zd n b f * 2^f * zn^(2^n)≤D * x^b * zd^(2^n):=by
  induction n generalizing b f with
  | zero =>
    rw [trial,pow_zero,pow_one,pow_one,mul_assoc,mul_comm (2^f)]
    exact Nat.div_mul_le_self _ _
  | succ n ih =>
    let u:=trial x zn zd n (b/2) (f/2)
    let v:=trial x zn zd (n+1) b f
    have hv:v * (D*2^(f%2))≤u^2 * x^(b%2):=by
      unfold v
      rw [trial]
      exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
    have hu:(u * 2^(f/2) * zn^(2^n))^2≤(D * x^(b/2) * zd^(2^n))^2 :=
      Nat.pow_le_pow_left (ih _ _) _
    apply Nat.le_of_mul_le_mul_left _ (by decide:0 < D)
    rw [split_pow 2 f,split_pow x b,pow_succ 2 n,pow_mul zn,pow_mul zd]
    calc
      _=v * (D*2^(f%2)) * (2^(f/2)*zn^(2^n))^2:=by
        rw [mul_pow]
        dsimp only [v]
        ac_rfl
      _≤(u^2 * x^(b%2)) * (2^(f/2)*zn^(2^n))^2:=Nat.mul_le_mul_right _ hv
      _=(u * 2^(f/2) * zn^(2^n))^2 * x^(b%2):=by
        rw [mul_pow _ _ 2,mul_pow _ _ 2,mul_pow _ _ 2]
        ac_rfl
      _≤(D * x^(b/2) * zd^(2^n))^2 * x^(b%2):=Nat.mul_le_mul_right _ hu
      _=_:=by
        rw [mul_pow,mul_pow,pow_two D]
        ac_rfl
theorem ratio {x zn zd n b f r:Nat} (hd:0 < zd)
    (ht:(r+1)*D≤trial x zn zd n b f) :
    (2:ℝ≥0)^f * ((r+1:ℝ≥0) * ((zn:ℝ≥0)/zd)^(2^n))≤(x:ℝ≥0)^b:=by
  have hu:=(Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ht)).trans
    (trial_bound x zn zd n b f)
  have hh:(2:Nat)^f * ((r+1)*zn^(2^n))≤x^b * zd^(2^n):=by
    apply Nat.le_of_mul_le_mul_left _ (by decide:0 < D)
    rw [← mul_assoc D (x^b)]
    exact (le_of_eq (by ac_rfl)).trans hu
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact_mod_cast hh
end
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumPowers
section SourceProjectedCrossingSumNum
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
def witness (F:Nat→Nat→Nat) (m r h g:Nat):Transfer :=
  let x:=tilt F m r h g
  ⟨credit m r h g,(x:ℝ≥0)/q,(Zn m r h x:ℝ≥0) / Zd m r h x⟩
theorem q_pos:(0:ℝ≥0) < q:=by exact_mod_cast (show 0 < q by decide)
theorem cd_pos {x:Nat} (m r h:Nat) (hx:1 < x):0 < Cd m r h x:=by
  unfold Cd q
  split <;> positivity
theorem zd_pos {x:Nat} (m r h:Nat) (hx:1 < x):0 < Zd m r h x:=by
  have:=cd_pos m r h hx
  unfold Zd q
  positivity
theorem cost_le (m r h g:Nat) :
    172+m+32*(r*65536+witnessExtra m r h g)≤cost m r g:=by
  unfold cost witnessExtra profileExtra
  dsimp only
  rw [show m-1-r=m-r-1 by lia]
  split <;> lia
theorem qx (x:Nat):(2:ℝ≥0)^32 * ((x:ℝ≥0)/q)=x:=by
  have he:(q:ℝ≥0)=2^32:=by rw [q,Nat.cast_pow,Nat.cast_ofNat]
  rw [← he,mul_div_cancel₀ _ q_pos.ne']
theorem cost_check (F:Nat→Nat→Nat) (hv : ∀ m≤37,valid F m=true) :
    costCheck (witness F):=by
  intro m r h g hr hr' hm hm' hl hu hg
  have hcheck:=index_ok F hv ⟨hr,hr',hm,hm',hl,hu,hg⟩
  simp only [ok_eq,okSpec,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨hx,_⟩,ht⟩:=hcheck
  have he:=ratio (zd_pos m r h hx) ht
  simp only [Transfer.check,witness,qx]
  refine ⟨by exact_mod_cast hx,?_⟩
  exact (mul_le_mul_left (pow_le_pow_right₀ (by norm_num:(1:ℝ≥0)≤2)
    (cost_le m r h g)) _).trans he
def C (m r h x:Nat):ℝ≥0:=(Cn m r h x:ℝ≥0) / Cd m r h x
def T (m r h x:Nat):ℝ≥0:=(Tn m r h x:ℝ≥0) / (Cd m r h x * (q:ℝ≥0))
theorem low_R {r:Nat} (hr:2≤r) (hr':r≤24):10000≤denominator r:=by
  have h:10000≤Nat.sqrt (2^32 / r) :=
    Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by lia:0 < r)).mpr (by lia))
  unfold denominator
  exact_mod_cast h
theorem bound₀ (m r h x:Nat) (hx:1 < x) :
    C m r h x + T m r h x * 32 / (10000*9999)≤(Zn m r h x:ℝ≥0) / Zd m r h x:=by
  have hd:(0:ℝ≥0) < Cd m r h x:=Nat.cast_pos.mpr (cd_pos m r h hx)
  have hq:=q_pos
  have h₀:Cn m r h x*q*10000*9999+Tn m r h x*32≤Zn m r h x:=le_max_left _ _
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₀:(_:ℝ≥0)≤_) zero_le)
  unfold C T Zd
  push_cast
  rw [le_div_iff₀ (by positivity),add_mul]
  apply le_of_eq
  field_simp
theorem bound₁ (m r h x:Nat) (hx:1 < x) :
    C m r h x / 32 + T m r h x * (10001/9999)≤(Zn m r h x:ℝ≥0) / Zd m r h x:=by
  have hd:(0:ℝ≥0) < Cd m r h x:=Nat.cast_pos.mpr (cd_pos m r h hx)
  have h₁:Cn m r h x*2^27*10000*9999+Tn m r h x*10000*10001≤Zn m r h x :=
    le_max_right _ _
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.cast_le.mpr h₁:(_:ℝ≥0)≤_) zero_le)
  unfold C T Zd q
  push_cast
  rw [le_div_iff₀ (by positivity),add_mul]
  apply le_of_eq
  field_simp
  ring
theorem denominator_le {R:ℝ≥0} (h:10000≤R) :
    (R+1)/(R-1)≤(10001:ℝ≥0)/9999:=by
  have h₁:=(show (1:ℝ≥0) < 10000 by norm_num).trans_le h
  rw [div_le_div_iff₀ (tsub_pos_of_lt h₁) (by norm_num),← NNReal.coe_le_coe,
    NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_sub h₁.le]
  rw [← NNReal.coe_le_coe] at h
  push_cast at h ⊢
  linarith only [h]
theorem row_check {m r h x:Nat} (hr:2≤r) (hr':r≤24) (hx:1 < x)
    (p:Fin r→Nat) (B:Nat) (hc:mass p ((x:ℝ≥0)/q) 0≤C m r h x)
    (ht : ∀ i:Fin r,mass p ((x:ℝ≥0)/q) i.succ≤T m r h x) :
    rowCheck p ⟨B,(x:ℝ≥0)/q,(Zn m r h x:ℝ≥0) / Zd m r h x⟩:=by
  have he:=low_R hr hr'
  have hd:(9999:ℝ≥0)≤denominator r - 1:=by
    exact le_tsub_of_add_le_right ((show (9999:ℝ≥0)+1≤10000 by norm_num).trans he)
  refine ⟨C m r h x,T m r h x,32,by norm_num,hc,ht,?_,?_⟩
  · refine le_trans ?_ (bound₀ m r h x hx)
    exact add_le_add le_rfl (div_le_div_of_nonneg_left zero_le (by norm_num)
      (mul_le_mul' he hd))
  · refine le_trans ?_ (bound₁ m r h x hx)
    exact add_le_add le_rfl (mul_le_mul_right (denominator_le he) _)
theorem T_eq (m r h x:Nat) (hx:1 < x) :
    T m r h x=first (m-h) h * ((x:ℝ≥0)/q) +
      (m-h:Nat) * ((x:ℝ≥0)/q) * (C m r h x - 1):=by
  have hd:(0:ℝ≥0) < Cd m r h x:=Nat.cast_pos.mpr (cd_pos m r h hx)
  have hq:=q_pos
  have hm:(C m r h x - 1) * Cd m r h x=(Cn m r h x:ℝ≥0) - Cd m r h x:=by
    rw [tsub_mul,one_mul,C,div_mul_cancel₀ _ hd.ne']
  rw [T,Tn]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_tsub (Cn m r h x) (Cd m r h x),← hm]
  field_simp
end
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumNum
section SourceProjectedCrossingSumClosed
namespace Lvm6.ProjectedCode.Width25.Low.Cross.Fee
open Finset
open scoped NNReal
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
def tailSum (s h:Nat) (x:ℝ≥0) :=
  ∑ j∈Ico 1 (s+1),(beta s h j:ℝ≥0) * x^j
theorem beta_sum (s h:Nat) (hs:1≤s) (x:ℝ≥0) :
    1 + (s+h:ℝ≥0)*x + x * tailSum s h x=(1+x)^s*(1+h*x):=by
  let F:=fun j => (s.choose j:ℝ≥0) * x^j
  have hbase:1 + ∑ j∈Ico 1 (s+1),F j=(1+x)^s:=by
    have he:=sum_range_add_sum_Ico F (Nat.succ_pos s)
    rw [sum_range_one] at he
    have h₀:F 0=1:=by simp [F]
    rw [h₀] at he
    rw [he,add_comm 1,add_pow]
    apply sum_congr rfl
    intro j _
    simp [F,mul_comm]
  have hshift:s*x + ∑ j∈Ico 1 (s+1),F (j+1) = ∑ j∈Ico 1 (s+1),F j:=by
    rw [sum_Ico_add' F,sum_Ico_succ_top (show 1+1≤s+1 by lia)]
    have h₁:F 1=s*x:=by simp [F]
    have he:F (s+1)=0:=by simp [F]
    rw [he,add_zero,← h₁,← sum_eq_sum_Ico_succ_bot (show 1 < s+1 by lia)]
  have he:x * tailSum s h x =
      (∑ j∈Ico 1 (s+1),F (j+1)) + h*x * ∑ j∈Ico 1 (s+1),F j:=by
    rw [tailSum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold F beta
    push_cast
    rw [pow_succ]
    ring
  rw [he,← hbase]
  calc
    _=1 + (s*x + ∑ j∈Ico 1 (s+1),F (j+1)) +
          h*x * (1 + ∑ j∈Ico 1 (s+1),F j):=by ring
    _=_:=by rw [hshift]; ring
theorem unscale (s h x:Nat) :
    (1+(x:ℝ≥0)/q)^s*(1+h*((x:ℝ≥0)/q)) * ((q:ℝ≥0)^s*q) =
      (q+(x:ℝ≥0))^s * (q+(h:ℝ≥0)*x):=by
  rw [mul_mul_mul_comm,← mul_pow]
  have hq:=q_pos
  rw [add_mul,div_mul_cancel₀ _ hq.ne',one_mul,add_mul,mul_assoc,div_mul_cancel₀ _ hq.ne',one_mul]
theorem C_general (m r h x:Nat) (hr:r≠2) (hs:1≤m-h) (hx:1 < x) :
    C m r h x=1 + tailSum (m-h) h ((x:ℝ≥0)/q):=by
  have hq:=q_pos
  have hp:(0:ℝ≥0) < x:=by exact_mod_cast (show 0 < x by lia)
  have hm:((m-h:Nat):ℝ≥0) + h=((m-1:Nat):ℝ≥0) + 1:=by
    exact_mod_cast (show m-h+h=m-1+1 by lia)
  have hu:=unscale (m-h) h x
  rw [← beta_sum _ _ hs,hm] at hu
  let Y:=tailSum (m-h) h ((x:ℝ≥0)/q)
  have he:((q:ℝ≥0) + x)^(m-h) * (q + (h:ℝ≥0)*x) =
      (1+Y) * ((q:ℝ≥0)^(m-h)*x) + (q:ℝ≥0)^(m-h)*(q+((m-1:Nat):ℝ≥0)*x):=by
    rw [← hu]
    dsimp only [Y]
    field_simp
    ring
  rw [C,Cn,Cd,ite_eq_right hr,ite_eq_right hr,Nat.cast_tsub,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,he,add_tsub_cancel_right,mul_div_cancel_right₀ _ (by positivity)]
theorem C_plane (m h x:Nat) :
    C m 2 h x=1 + first (m-h) h*((x:ℝ≥0)/q) + ((x:ℝ≥0)/q)^2:=by
  have hq:=q_pos
  rw [C,Cn,Cd,ite_eq_left rfl,ite_eq_left rfl]
  push_cast
  field_simp
theorem moment_eq (m r h x:Nat) (hs:1≤m-h) (hx:1 < x) :
    moment (b r (m-h) h) (stop r (m-h)) ((x:ℝ≥0)/q) 0=C m r h x:=by
  rw [moment_zero _ _ _ (by simp [b])]
  by_cases hr:r=2
  · subst r
    rw [C_plane,stop,ite_eq_left rfl,sum_Ico_succ_top (by decide:1≤2),
      sum_Ico_succ_top (by decide:1≤1)]
    simp [b,beta_one,add_assoc]
  · rw [C_general m r h x hr hs hx,stop,ite_eq_right hr]
    apply congrArg (1 + ·)
    apply sum_congr rfl
    intro j hj
    have he:=(mem_Ico.mp hj).1
    rw [b,ite_eq_right (by lia : ¬(j=0∨r=2∧j=2))]
theorem checked_rows {r m h g x:Nat} (p:Fin r→Nat) (hp : ∀ i,0 < p i)
    (hm:m=(∑ i,p i)+1) (hh:h=univ.sup p)
    (hd:dimensions m r h g) (hu:ok m r h g x=true) :
    rowCheck p ⟨credit m r h g,(x:ℝ≥0)/q,(Zn m r h x:ℝ≥0) / Zd m r h x⟩:=by
  obtain ⟨hr,hr',_,_,_,he,_⟩:=hd
  have hs:r≤m-h:=by
    have ht:=extras_sum p hp
    lia
  have hh':0 < h:=by
    let i:Fin r:=⟨0,by lia⟩
    rw [hh]
    exact (hp i).trans_le (le_sup (f:=p) (mem_univ i))
  simp only [ok_eq,okSpec,Bool.and_eq_true,decide_eq_true_eq] at hu
  have hx:=hu.1.1
  have hm₀:=moment_eq m r h x (by lia) hx
  refine row_check hr hr' hx p _ ((mass_le p hp hr hm hh hs _ 0).trans_eq hm₀) ?_
  intro i
  apply (mass_le p hp hr hm hh hs _ i.succ).trans
  have hxe:((m-h:Nat):ℝ≥0) * (x/q)≤1:=by
    rw [← mul_div_assoc,div_le_iff₀ q_pos,one_mul]
    exact_mod_cast hu.1.2
  have hn:1≤stop r (m-h):=by unfold stop; split <;> lia
  have ht:=moment_pos (b r (m-h) h) ((x:ℝ≥0)/q) hxe hn
    (by simp [b]) (fun _ => b_step hr hs hh') i.val
  have hb:b r (m-h) h 1=first (m-h) h:=by simp [b,beta_one]
  rw [hm₀,hb,← T_eq m r h x hx] at ht
  exact ht
end
end Lvm6.ProjectedCode.Width25.Low.Cross.Fee
end SourceProjectedCrossingSumClosed
section SourceProjectedCrossingSumFinish
namespace Lvm6.ProjectedCode.Width25.Low
open Finset
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Cross.Fee
theorem check_profiles (F:Nat→Nat→Nat) (hv : ∀ m≤37,valid F m=true) :
    profileCheck (witness F):=by
  intro r hr hr' p hp hs g hg
  obtain ⟨hm,hl,hu⟩:=profile_range p hp hr
  have hd:dimensions ((∑ i,p i)+1) r (univ.sup p) g :=
    ⟨hr,hr',hm,by lia,hl,hu,line_index p hp g hg⟩
  exact ⟨credit_le p hr hp hs g hg,checked_rows p hp rfl rfl hd (index_ok F hv hd)⟩
theorem arithmetic:costCheck (witness angles)∧profileCheck (witness angles) :=
  ⟨cost_check angles (fun _ => checked),check_profiles angles (fun _ => checked)⟩
end Cross.Fee
variable {H:Type} [Field H] [Fintype H] [DecidableEq H]
theorem fixedRare_of_estimate (P:Domain H) (lift:Fin (2^32) ≃ H)
    (geo:Geometry.estimate P):fixedRare P allowance :=
  fixedRare_of_geometry P lift geo (Cross.Fee.witness Cross.Fee.angles)
    Cross.Fee.arithmetic.1 Cross.Fee.arithmetic.2
theorem lowRank_of_estimate (P:Domain H) (lift:Fin (2^32) ≃ H)
    (hi:Outer.interp P) (geo:Geometry.estimate P) :
    (lowRank P).card * 2^174≤59 * Fintype.card (Table H) :=
  low_of_crossings P lift hi (fixedRare_of_estimate P lift geo)
end
end Lvm6.ProjectedCode.Width25.Low
end SourceProjectedCrossingSumFinish
end
