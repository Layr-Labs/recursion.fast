import ProjectedGeometry
import QuadClaim
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
namespace Lvm6.ProjectedCode.Width25
namespace Window
noncomputable def value {H:Type} [Field H] (P:Quad.Window.Parent H 4194304 65536) (m:Fin 65536→H) (j:Row):=Polynomial.eval (P.point j) (P.poly m)
def nextRow (j:Row) (i:Fin 24):Row:=⟨(j.val+i.val+1)%4194304,by omega⟩
theorem iterate (j:Row) (i:Fin 24) :
    ((finRotate 4194304)^[i.val+1]) j=nextRow j i:=by
  let t:Row:=⟨i.val+1,by omega⟩
  change ((finRotate 4194304)^[t.val]) j=_
  rw [←finCycle_eq_finRotate_iterate,finCycle_apply]
  exact Fin.ext (by simp only [Fin.val_add,t,nextRow,add_assoc])
end Window
namespace OuterEnd
abbrev Domain (H:Type) [Field H]:=Quad.Window.Parent H 4194304 65536
noncomputable def entry {H:Type} [Field H] (P:Domain H):Rows H 4194304 65536 :=
  fun j => (Polynomial.leval (P.point j)).comp P.poly
end OuterEnd
end Lvm6.ProjectedCode.Width25
section SourceQuadECSpan
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H V:Type} [Field H] [AddCommGroup V] [Module H V] {k:Nat}
theorem extend (v:Fin k→V) (hv:LinearIndependent H v)
    (x:V) (hx:x∉Submodule.span H (Set.range v)) :
    LinearIndependent H (Fin.cons x v:Fin (k+1)→V):=by
  rw [Fintype.linearIndependent_iff] at *
  intro a ha
  rw [Fin.sum_univ_succ] at ha
  simp only [Fin.cons_zero,Fin.cons_succ] at ha
  have h:a 0=0:=by
    by_contra hn
    apply hx
    refine (Submodule.smul_mem_iff _ hn).mp ?_
    rw [eq_neg_of_add_eq_zero_left ha]
    exact Submodule.neg_mem _ ((Submodule.mem_span_range_iff_exists_fun H).mpr
      ⟨fun i => a i.succ,rfl⟩)
  rw [h,zero_smul,zero_add] at ha
  exact Fin.cases h (hv (fun i => a i.succ) ha)
theorem span_bound {A:Type} (g:A→V) (n:Nat)
    (h : ∀ {m:Nat} (a:Fin m→A),LinearIndependent H (g ∘ a)→m≤n) :
    ∃ m≤n,∃ v:Fin m→V,∀ x,g x∈Submodule.span H (Set.range v):=by
  have go (m:Nat) (hm:m≤n) (a:Fin m→A) (ha:LinearIndependent H (g ∘ a)) :
      ∃ t≤n,∃ v:Fin t→V,∀ x,g x∈Submodule.span H (Set.range v):=by
    induction hm using Nat.decreasingInduction with
    | self =>
      refine ⟨n,le_rfl,g ∘ a,fun x => ?_⟩
      by_contra hn
      have he:g ∘ (Fin.cons x a:Fin (n+1)→A) =
          (Fin.cons (g x) (g ∘ a):Fin (n+1)→V):=by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      exact (Nat.not_succ_le_self n) (h _ (he.symm ▸ extend _ ha _ hn))
    | of_succ m hm ih =>
      by_cases hs : ∀ x,g x∈Submodule.span H (Set.range (g ∘ a))
      · exact ⟨m,hm.le,g ∘ a,hs⟩
      push Not at hs
      obtain ⟨x,hx⟩:=hs
      apply ih (Fin.cons x a)
      have he:g ∘ (Fin.cons x a:Fin (m+1)→A) =
          (Fin.cons (g x) (g ∘ a):Fin (m+1)→V):=by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      rw [he]
      exact extend _ ha _ hx
  exact go 0 (Nat.zero_le _) Fin.elim0 linearIndependent_empty_type
abbrev Values (H:Type):=Fin 25→H
abbrev Coeff (H:Type) (k:Nat):=Fin k→H
def small (Y:Fin k→Values H) (I:Support) (n:Nat):Prop :=
  ∃ m≤n,∃ code:Coeff H k→Coeff H m,∀ a b,code a=code b →
    ∀ i∈I,∀ l∈I,
      (∑ t,a t • Y t) i - (∑ t,a t • Y t) l =
      (∑ t,b t • Y t) i - (∑ t,b t • Y t) l
def diffCol (I:Support) (y:Values H) (p:Pairs I):=y p.1 - y p.2
theorem small_of_span {I:Support} (Y:Fin k→Values H) {m n:Nat} (hm:m≤n)
    (v:Fin m→Pairs I→H)
    (hv : ∀ i,diffCol I (Y i)∈Submodule.span H (Set.range v)):small Y I n:=by
  have hs (a:Coeff H k) : ∃ c:Coeff H m,
      ∑ j,c j • v j = ∑ i,a i • diffCol I (Y i) :=
    (Submodule.mem_span_range_iff_exists_fun H).mp
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i))
  choose c hc using hs
  refine ⟨m,hm,c,?_⟩
  intro a b hab i hi l hl
  have he:=congrFun ((hc a).symm.trans ((congrArg (fun z:Coeff H m => ∑ j,z j • v j)
    hab).trans (hc b))) (⟨i,hi⟩,⟨l,hl⟩)
  simpa only [Values,Pairs,Coeff,Finset.sum_apply,diffCol,Pi.smul_apply,smul_sub,sum_sub_distrib] using he
variable (P:OuterEnd.Domain H)
def values (d:Differences H) (j:Row) (i:Fin 25):H:=value P (translate d i) j
def forms (d:Differences H) (j:Row) (I:Support) (a:H × Taps H) :=
  a.1 • anchor (OuterEnd.entry P) d j I + randomColumns (OuterEnd.entry P) d j I a.2
theorem at_anchor (d:Differences H) (j:Row) (I:Support) :
    diffCol I (values P d j)=forms P d j I (1,0):=by
  funext p
  simp only [forms,one_smul,map_zero,add_zero]
  change OuterEnd.entry P j _ - OuterEnd.entry P j _=OuterEnd.entry P j (difference d p)
  rw [difference,map_sub]
theorem at_tail (d:Differences H) (j:Row) (I:Support) (t:Fin 24) :
    diffCol I (values P d (nextRow j t))=forms P d j I (0,Pi.single t 1):=by
  funext p
  simp [forms,randomColumns,Outer.tail,Window.iterate,Pi.single_apply,mul_ite]
  change OuterEnd.entry P (nextRow j t) _ - OuterEnd.entry P (nextRow j t) _ =
    OuterEnd.entry P (nextRow j t) (difference d p)
  rw [difference,map_sub]
def block (hk:k≤24) (d:Differences H) (j:Row) (i:Fin k):Values H :=
  values P d (nextRow j (i.castLE hk))
theorem second (j:Row) (t:Fin 24) (ht:0 < t.val) :
    nextRow j t=nextRow (j+1) ⟨t.val-1,by omega⟩:=by
  apply Fin.ext
  simp only [nextRow,Fin.val_add,Fin.val_one]
  rw [add_assoc ((j.val + 1) % 4194304),Nat.mod_add_mod]
  omega
theorem block_small (hk:k≤24) (d:Differences H) (j z:Row)
    (hz:z=j∨z=j+1) (s:State) (hs:0 < loss s) (hr:rankCondition (OuterEnd.entry P) d z s) :
    small (block P hk d j) (labels s) (rank s - loss s):=by
  have hbound : ∀ {m} (a:Fin m→H × Taps H),
      LinearIndependent H (forms P d z (labels s) ∘ a)→m≤rank s - loss s:=by
    intro m a ha
    have h:=hr hs m (fun i => (a i).1) (fun i => (a i).2) ha
    omega
  obtain ⟨m,hm,v,hv⟩:=span_bound _ _ hbound
  apply small_of_span _ hm v
  intro i
  unfold block
  rcases hz with rfl | rfl
  · rw [at_tail]
    exact hv _
  · by_cases ht:(i.castLE hk).val=0
    · rw [show nextRow j (i.castLE hk)=j+1 by
        apply Fin.ext
        simp [nextRow,Fin.val_add,show i.val=0 from ht],at_anchor]
      exact hv _
    · rw [second j _ (Nat.pos_of_ne_zero ht),at_tail]
      exact hv _
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSpan
section SourceQuadECOverlap
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
def agrees (I:Support) (x y:Values H) :=
  ∀ i∈I,∀ l∈I,x i - x l=y i - y l
def recovers (U I J C:Support) (H:Type) [Field H] :=
  ∀ x y:Values H,(∀ i∈C,x i=y i)→agrees I x y→agrees J x y →
    ∀ i∈U,x i=y i
theorem recover_piece {x y:Values H} {I:Support} {u:Fin 25} (hu:u∈I)
    (he:x u=y u) (ha:agrees I x y) : ∀ i∈I,x i=y i:=by
  intro i hi
  have h:=ha i hi u hu
  rwa [he,sub_left_inj] at h
theorem encode_single {U I:Support} (hI:I.Nonempty) (hs:I ⊆ U) :
    ∃ C,recovers U I ∅ C H∧C.card + I.card≤U.card + 1:=by
  obtain ⟨u,hu⟩:=hI
  refine ⟨insert u (U \ I),?_,?_⟩
  · intro x y hc hi _ i hiU
    by_cases h:i∈I
    · exact recover_piece hu (hc _ (mem_insert_self _ _)) hi i h
    · exact hc _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hiU,h⟩))
  · have h₀:=card_insert_le u (U \ I)
    have h₁:=card_sdiff_add_card_eq_card hs
    omega
theorem encode_pair {U I J:Support} (hI:I.Nonempty) (hJ:J.Nonempty)
    (hs:I ⊆ U) (ht:J ⊆ U) :
    ∃ C,recovers U I J C H ∧
      C.card + I.card + J.card≤U.card + 2 + ((I∩J).card - 1):=by
  let D:=U \ (I∪J)
  have h₁:D.card + (I∪J).card=U.card:=card_sdiff_add_card_eq_card (union_subset hs ht)
  have h₂:=card_union_add_card_inter I J
  by_cases hn:(I∩J).Nonempty
  · obtain ⟨u,hu⟩:=hn
    refine ⟨insert u D,?_,?_⟩
    · intro x y hc hi hj i hiU
      have he:=hc _ (mem_insert_self _ _)
      by_cases h:i∈I∪J
      · rcases mem_union.mp h with hi' | hj'
        · exact recover_piece (mem_inter.mp hu).1 he hi i hi'
        · exact recover_piece (mem_inter.mp hu).2 he hj i hj'
      · exact hc _ (mem_insert_of_mem (mem_sdiff.mpr ⟨hiU,h⟩))
    · have h₃:=card_insert_le u D
      omega
  · obtain ⟨u,hu⟩:=hI
    obtain ⟨v,hv⟩:=hJ
    refine ⟨insert u (insert v D),?_,?_⟩
    · intro x y hc hi hj i hiU
      by_cases h:i∈I∪J
      · rcases mem_union.mp h with hi' | hj'
        · exact recover_piece hu (hc _ (mem_insert_self _ _)) hi i hi'
        · exact recover_piece hv (hc _ (mem_insert_of_mem (mem_insert_self _ _))) hj i hj'
      · exact hc _ (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hiU,h⟩)))
    · have h₃:=card_insert_le u (insert v D)
      have h₄:=card_insert_le v D
      have h₅:(I∩J).card=0:=card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
      omega
def combine (Y:Fin k→Values H) (a:Coeff H k):Values H := ∑ i,a i • Y i
def separates (Y:Fin k→Values H) (U:Support) (T:Finset (Fin k)) :=
  ∀ a b,(∀ i∈T,a i=b i)→(∀ i∈U,combine Y a i=combine Y b i)→a=b
theorem small_empty (Y:Fin k→Values H):small Y ∅ 0:=by
  refine ⟨0,le_rfl,fun _ => 0,?_⟩
  simp
theorem translated_agrees {I:Support} {x y:Values H} (h:agrees I x y) (a b:H) :
    agrees I (fun i => x i + a) (fun i => y i + b):=by
  intro i hi l hl
  simpa only [add_sub_add_right_eq_sub] using h i hi l hl
variable [Fintype H]
theorem compress {Y:Fin k→Values H} {T:Finset (Fin k)} {U I J C:Support}
    {n m:Nat} (hz : ∀ i,Y i 0=0) (hU:0∈U) (hsep:separates Y U T)
    (hc:recovers U I J C H) (hi:small Y I n) (hj:small Y J m) :
    k + 1≤T.card + C.card + n + m:=by
  obtain ⟨p,hp,f,hf⟩:=hi
  obtain ⟨q,hq,g,hg⟩:=hj
  let enc:=fun a:Coeff H k × H =>
    (((fun i : ↥T => a.1 i.val),(fun i : ↥C => combine Y a.1 i.val + a.2)),f a.1,g a.1)
  have hinj:Function.Injective enc:=by
    rintro ⟨a,u⟩ ⟨b,v⟩ hab
    simp only [enc,Prod.mk.injEq] at hab
    obtain ⟨⟨ht,he⟩,h₁,h₂⟩:=hab
    have hw:=hc (fun i => combine Y a i + u) (fun i => combine Y b i + v)
      (fun i hi => congrFun he ⟨i,hi⟩)
      (translated_agrees (x:=combine Y a) (y:=combine Y b) (hf _ _ h₁) u v)
      (translated_agrees (x:=combine Y a) (y:=combine Y b) (hg _ _ h₂) u v)
    have hzero (c:Coeff H k):combine Y c 0=0:=by
      simp only [combine,Values,Finset.sum_apply,Pi.smul_apply,hz,smul_zero,sum_const_zero]
    have huv:=hw 0 hU
    rw [hzero,hzero,zero_add,zero_add] at huv
    subst v
    exact Prod.ext (hsep a b (fun i hi => congrFun ht ⟨i,hi⟩)
      (fun i hi => add_right_cancel (hw i hi))) rfl
  have h:=Fintype.card_le_of_injective enc hinj
  simp only [Coeff,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  have h':Fintype.card H ^ (k+1)≤Fintype.card H ^ (T.card + C.card + (p+q)):=by
    rw [pow_succ,pow_add,pow_add,pow_add]
    exact h
  have:=(Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h'
  omega
theorem loss_le {Y:Fin k→Values H} {T:Finset (Fin k)} {U:Support}
    (hz : ∀ i,Y i 0=0) (hU:0∈U) (hc:U.card=k+1) (hsep:separates Y U T)
    {s:State} (hi:labels s ⊆ U) (hs:0 < loss s)
    (hr:small Y (labels s) (rank s - loss s)):loss s≤T.card:=by
  have hn:loss s≤(labels s).card - 1:=s.property.2
  obtain ⟨C,hC,hc'⟩:=encode_single (H:=H) (card_pos.mp (by omega)) hi
  have h:=compress hz hU hsep hC hr (small_empty Y)
  unfold rank at h
  omega
theorem bonus_le {Y:Fin k→Values H} {T:Finset (Fin k)} {U:Support}
    (hz : ∀ i,Y i 0=0) (hU:0∈U) (hc:U.card=k+1) (hsep:separates Y U T)
    {s t:State} (hi:labels s ⊆ U) (hj:labels t ⊆ U) (he:extra s t)
    (hr:small Y (labels s) (rank s - loss s))
    (ht:small Y (labels t) (rank t - loss t)):loss s + 1≤T.card:=by
  have hn:loss s≤(labels s).card - 1:=s.property.2
  have hm:loss t≤(labels t).card - 1:=t.property.2
  obtain ⟨heq,hpos,hcI⟩:=he
  obtain ⟨C,hC,hc'⟩:=encode_pair (H:=H) (card_pos.mp (by omega)) (card_pos.mp (by omega)) hi hj
  have h:=compress hz hU hsep hC hr ht
  unfold rank at h
  omega
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECOverlap
section SourceQuadECFold
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat} (P:OuterEnd.Domain H)
def active (hk:k≤24):Support:=Iic ⟨k,by omega⟩
theorem active_zero (hk:k≤24):0∈active hk:=mem_Iic.mpr (Nat.zero_le _)
theorem active_card (hk:k≤24):(active hk).card=k+1:=Fin.card_Iic _
def columns (hk:k≤24) (d:Fin k→Scalar H) (j:Row) (i:Fin k):Coeff H k :=
  fun t => OuterEnd.entry P (nextRow j (i.castLE hk)) (d t)
def response (X:Fin k→Coeff H k) (a:Coeff H k):Coeff H k →ₗ[H] H :=
  ∑ i,a i • ∑ t,X i t • (LinearMap.proj t:Coeff H k →ₗ[H] H)
theorem on_basis (hk:k≤24) (d:Fin k→Scalar H) (j:Row)
    (B:Fin k→Coeff H k) (a:Coeff H k) (t:Fin k) :
    response (columns P hk d j) a (B t) =
      combine (block P hk (changeBasis B d) j) a (t.castLE hk).succ:=by
  simp only [response,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,combine,
    Values,Finset.sum_apply,Pi.smul_apply,block,values,translate,Fin.cons_succ,changeBasis,
    Fin.val_castLE,dite_eq_left t.isLt,columns]
  apply sum_congr rfl
  intro i _
  change _=a i • OuterEnd.entry P (nextRow j (i.castLE hk)) (∑ r,B t r • d r)
  rw [map_sum]
  apply congrArg (a i • ·)
  refine sum_congr rfl fun r _ => ?_
  rw [map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
theorem on_unit (X:Fin k→Coeff H k) (a:Coeff H k) (t:Fin k) :
    response X a (Pi.single t 1)=(∑ i,a i • X i) t:=by
  simp [response,LinearMap.sum_apply,Coeff,Finset.sum_apply,Pi.single_apply]
theorem fixed_sum {X Z:Fin k→Coeff H k} {T:Finset (Fin k)}
    (h : ∀ i∉T,Z i=X i) {a b:Coeff H k} (he : ∀ i∈T,a i=b i)
    (hs : ∑ i,a i • X i = ∑ i,b i • X i) :
    ∑ i,a i • Z i = ∑ i,b i • Z i:=by
  rw [← sub_eq_zero,← sum_sub_distrib]
  rw [← sub_eq_zero,← sum_sub_distrib] at hs
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hs
  by_cases hi:i∈T
  · rw [he i hi,sub_self,sub_self]
  · rw [h i hi]
variable [Fintype H]
theorem basis_ext (B:Fin k→Coeff H k) (hb:LinearIndependent H B)
    (L M:Coeff H k →ₗ[H] H) (he : ∀ t,L (B t)=M (B t)) (x:Coeff H k) :
    L x=M x:=by
  let g:Coeff H k→Coeff H k:=fun a => ∑ t,a t • B t
  have hi:Function.Injective g :=
    fun a b h => funext (Fintype.linearIndependent_iffₛ.mp hb a b h)
  obtain ⟨a,rfl⟩:=((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩).2 x
  simp only [g,map_sum,map_smul,he]
theorem separates_block (hk:k≤24) (d:Fin k→Scalar H) (j:Row)
    (B:Fin k→Coeff H k) (hb:LinearIndependent H B) (T:Finset (Fin k))
    (Z:Fin k→Coeff H k) (ho : ∀ i∉T,Z i=columns P hk d j i)
    (hz:LinearIndependent H Z) :
    separates (block P hk (changeBasis B d) j) (active hk) T:=by
  intro a b hab he
  apply funext
  apply Fintype.linearIndependent_iffₛ.mp hz a b
  apply fixed_sum ho hab
  funext t
  rw [← on_unit,← on_unit]
  refine basis_ext B hb _ _ (fun r => ?_) _
  rw [on_basis,on_basis]
  exact he _ (mem_Iic.mpr (show r.val+1≤k from r.isLt))
omit [Fintype H] in
theorem block_zero (hk:k≤24) (d:Differences H) (j:Row) (i:Fin k) :
    block P hk d j i 0=0:=by
  simp [block,values,translate,value]
def forced (B:BasisRows H k) (f:Row→State) (j:Row):Nat :=
  if B j=B (j+1) then orderAt (f j) (f (j+1))
  else max (loss (f j)) (loss (f (j+1)))
variable [DecidableEq H]
omit [Field H] [Fintype H] in
theorem forced_total (B:BasisRows H k) (f:Row→State) :
    (∑ j,forced B f j)=gain B f + ∑ j,loss (f j):=by
  have hs:=Equiv.sum_comp (Equiv.addRight (1:Row)) (fun j => loss (f j))
  rw [gain,← hs,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  change forced B f j=_ + loss (f (j+1))
  unfold forced orderAt
  split <;> omega
omit [DecidableEq H] in
theorem replacements (hk:k≤24) (B:BasisRows H k) (f:Row→State) (hv:valid B f)
    (d:Fin k→Scalar H) (hd:d∈locus (OuterEnd.entry P) B f) (j:Row)
    (T:Finset (Fin k)) (Z:Fin k→Coeff H k)
    (ho : ∀ i∉T,Z i=columns P hk d j i) (hz:LinearIndependent H Z) :
    forced B f j≤T.card:=by
  have hr:=(mem_filter.mp hd).2.2
  have hs (z:Row):=separates_block P hk d j (B z) (hv.1 z) T Z ho hz
  have hu (z:Row):labels (f z) ⊆ active hk :=
    fun i hi => mem_Iic.mpr (hv.2 z i hi)
  have bound (z:Row) (h:z=j∨z=j+1):loss (f z)≤T.card:=by
    by_cases hpos:0 < loss (f z)
    · exact loss_le (block_zero P hk _ j) (active_zero hk) (active_card hk) (hs z)
        (hu z) hpos (block_small P hk _ j z h _ hpos (hr z))
    · omega
  have hm:=max_le (bound j (.inl rfl)) (bound (j+1) (.inr rfl))
  unfold forced orderAt
  split
  · rename_i hb
    split
    · rename_i he
      have ha:=block_small P hk _ j (j+1) (.inr rfl) _ (he.1 ▸ he.2.1) (hr (j+1))
      rw [← hb] at ha
      rw [← he.1,max_self]
      exact bonus_le (block_zero P hk _ j) (active_zero hk) (active_card hk) (hs j)
        (hu j) (hu (j+1)) he (block_small P hk _ j j (.inl rfl) _ he.2.1 (hr j)) ha
    · exact hm
  · exact hm
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECFold
section SourceQuadECExpansion
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H:Type} [Field H] {k:Nat}
abbrev Square (H:Type) (k:Nat):=Fin k→Coeff H k
structure Alternating (H:Type) [Field H] (k:Nat) where
  form:Square H k→H
  linear:Square H k→Fin k→Coeff H k →ₗ[H] H
  update : ∀ X i x,linear X i x=form (Function.update X i x)
  repeated : ∀ X i j,i≠j→X i=X j→form X=0
theorem Alternating.independent (D:Alternating H k) {X:Square H k}
    (hn:D.form X≠0):LinearIndependent H X:=by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h:=congrArg (D.linear X i) ha
  rw [map_sum,map_zero,sum_eq_single_of_mem i (mem_univ i)] at h
  · rw [map_smul,D.update,Function.update_eq_self,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  · intro j _ hj
    rw [map_smul,D.update,D.repeated _ i j hj.symm,smul_zero]
    rw [Function.update_self,Function.update_of_ne hj]
def terms (k m:Nat):Finset (Fin k→Fin (m+1)) :=
  univ.filter fun a => ∑ i,(a i).val=m
def coefficient (D:Alternating H k) (A:Nat→Square H k) (m:Nat):H :=
  ∑ a∈terms k m,D.form (fun i => A (a i).val i)
theorem changed_le {m:Nat} (a:Fin k→Fin (m+1)) (ha:a∈terms k m) :
    (univ.filter fun i => 0 < (a i).val).card≤m:=by
  rw [card_filter]
  apply le_trans _ (mem_filter.mp ha).2.le
  apply sum_le_sum
  intro i _
  split <;> omega
def vanishes (u:Nat→H) (s:Nat) := ∀ m < s,u m=0
theorem normalize {u v w:Nat→H} {s:Nat} (hu:vanishes u s)
    (hv:v 0≠0) (h : ∀ m,u m = ∑ i∈range (m+1),w i * v (m-i)) :
    vanishes w s:=by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hh:=h m
    rw [hu m hm,sum_range_succ,sum_eq_zero,zero_add,Nat.sub_self] at hh
    · exact (mul_eq_zero.mp hh.symm).resolve_right hv
    · intro i hi
      have hi':=mem_range.mp hi
      rw [ih i hi' (hi'.trans hm),zero_mul]
variable [Fintype H] (P:OuterEnd.Domain H)
theorem determinant_vanishes (hk:k≤24) (B:BasisRows H k) (f:Row→State)
    (hv:valid B f) (d:Fin k→Scalar H) (hd:d∈locus (OuterEnd.entry P) B f) (j:Row)
    (D:Alternating H k) (A:Nat→Square H k) (ha:A 0=columns P hk d j) :
    vanishes (coefficient D A) (forced B f j):=by
  intro m hm
  apply sum_eq_zero
  intro a ht
  by_contra hn
  have ho : ∀ i∉(univ.filter fun i => 0 < (a i).val),A (a i).val i=columns P hk d j i:=by
    intro i hi
    rw [mem_filter_univ] at hi
    rw [Nat.eq_zero_of_not_pos hi,ha]
  exact (not_le.mpr hm) ((replacements P hk B f hv d hd j _ _ ho
    (D.independent hn)).trans (changed_le a ht))
theorem normalized_vanishes (hk:k≤24) (B:BasisRows H k) (f:Row→State)
    (hv:valid B f) (d:Fin k→Scalar H) (hd:d∈locus (OuterEnd.entry P) B f)
    (D:Alternating H k) (A:Row→Nat→Square H k)
    (ha : ∀ j,A j 0=columns P hk d j)
    (v w:Row→Nat→H) (hu : ∀ j,v j 0≠0)
    (he : ∀ j m,coefficient D (A j) m = ∑ i∈range (m+1),w j i * v j (m-i)) :
    ∀ j,vanishes (w j) (forced B f j) :=
  fun j => normalize (determinant_vanishes P hk B f hv d hd j D (A j) (ha j)) (hu j) (he j)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECExpansion
