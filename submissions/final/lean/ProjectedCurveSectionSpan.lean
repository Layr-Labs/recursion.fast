import ProjectedCurveExpansion

-- ProjectedCurveResultant.lean
section
section SourceQuadECCuts
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {C A:Type}
structure Data (C:Type) where
  dim:C→Nat
  deg:C→Nat
namespace Data
variable (D:Data C)
def proper (d:Nat) (c:C) (children:Finset C) :=
  (∀ x∈children,D.dim x < D.dim c)∧(∑ x∈children,D.deg x)≤d * D.deg c
inductive Cuts (D:Data C) (d:Nat):Finset C→Finset C→Prop
  | refl (S:Finset C):Cuts D d S S
  | step {S T:Finset C} (g:C→Finset C) (hs:T ⊆ S.biUnion g)
      (hb : ∀ c∈S,g c ⊆ {c}∨D.proper d c (g c)):Cuts D d S T
  | trans {S T U:Finset C} (h₁:Cuts D d S T) (h₂:Cuts D d T U):Cuts D d S U
def mass (d:Nat) (S:Finset C) := ∑ c∈S,D.deg c * d ^ D.dim c
theorem proper_mass {c:C} {S:Finset C} {e d:Nat} (hd:0 < d)
    (h:D.proper e c S) :
    D.mass d S * d≤e * (D.deg c * d ^ D.dim c):=by
  rw [mass,sum_mul]
  calc
    _ ≤ ∑ x∈S,D.deg x * d ^ D.dim c:=by
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc,← pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd (h.1 x hx))
    _≤_:=by rw [← sum_mul,← mul_assoc]; exact Nat.mul_le_mul_right _ h.2
theorem sum_children (g:C→Finset C) (f:C→Nat) (S:Finset C) :
    ∑ x∈S.biUnion g,f x ≤ ∑ c∈S,∑ x∈g c,f x:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [biUnion_insert,sum_insert ha]
    have:(∑ x∈g a∪S.biUnion g,f x) + (∑ x∈g a∩S.biUnion g,f x) =
        (∑ x∈g a,f x) + ∑ x∈S.biUnion g,f x:=sum_union_inter
    omega
theorem cuts_mass {S T:Finset C} {d:Nat} (hd:0 < d) (h:D.Cuts d S T) :
    D.mass d T≤D.mass d S:=by
  induction h with
  | refl => exact le_rfl
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁
  | @step S T g hs hb =>
    unfold mass
    refine (sum_le_sum_of_subset hs).trans ?_
    apply (sum_children g _ S).trans
    refine sum_le_sum fun c hc => ?_
    rcases hb c hc with he | he
    · exact (sum_le_sum_of_subset he).trans_eq (sum_singleton _ _)
    · apply Nat.le_of_mul_le_mul_right _ hd
      exact (D.proper_mass hd he).trans_eq (mul_comm _ _)
def Slicing (points:C→Finset A) (q:Nat) :=
  (∀ c,D.dim c=0→(points c).card≤D.deg c) ∧
  ∀ c,0 < D.dim c → ∃ slices:Fin q→Finset C,
    points c ⊆ univ.biUnion (fun i => (slices i).biUnion points) ∧
    ∀ i,D.proper 1 c (slices i)
theorem rational {points:C→Finset A} {q:Nat} (hq:0 < q)
    (h:D.Slicing points q) (c:C):(points c).card≤D.deg c * q ^ D.dim c:=by
  induction he:D.dim c using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn:n=0
    · rw [hn,pow_zero,mul_one]
      exact h.1 c (he.trans hn)
    obtain ⟨s,hs,hb⟩:=h.2 c (by omega)
    apply ((card_le_card hs).trans card_biUnion_le).trans
    let m:=D.deg c * q ^ (n-1)
    have hm (i:Fin q):((s i).biUnion points).card≤m:=by
      apply card_biUnion_le.trans
      refine le_trans (sum_le_sum fun x hx => ih (D.dim x) (by have:=(hb i).1 x hx; omega) x rfl) ?_
      apply Nat.le_of_mul_le_mul_right _ hq
      apply (D.proper_mass hq (hb i)).trans
      rw [one_mul,show D.dim c=n by assumption]
      unfold m
      rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
    apply (sum_le_card_nsmul _ _ _ (fun i _ => hm i)).trans
    rw [smul_eq_mul,card_univ,Fintype.card_fin,mul_comm]
    unfold m
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega)]
theorem cross {a b m n:Nat} (h:a≤b) (hm:m≤n) :
    b^m * a^n≤a^m * b^n:=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc,mul_comm (b^m)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
theorem switch {a b t N M:Nat} {S:Finset C} (ha:0 < a) (hab:a≤b)
    (hc : ∀ x∈S,D.dim x + t≤N) (hm:D.mass a S * a^t≤M * a^N) :
    D.mass b S * b^t≤M * b^N:=by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ha N)
  calc
    _≤D.mass a S * a^t * b^N:=by
      simp only [mass,sum_mul]
      refine sum_le_sum fun x hx => ?_
      rw [mul_assoc (D.deg x),← pow_add,mul_assoc (D.deg x),mul_assoc (D.deg x) (a^_),
        ← pow_add,mul_assoc (D.deg x)]
      exact Nat.mul_le_mul_left _ (cross hab (hc x hx))
    _≤_:=(Nat.mul_le_mul_right _ hm).trans_eq (mul_right_comm _ _ _)
end Data
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECCuts
section SourceQuadECWeights
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
def minor (s:State):Nat:=rank s - loss s + 1
def idle:State:=⟨(∅,0),by simp⟩
def keep (u:Nat) (s:State):State :=
  if loss s=0∨minor s≤u then s else idle
def stage (f:Row→State) (u:Nat) (j:Row):=keep u (f j)
def total (f:Row→State) := ∑ j,loss (f j)
def factors (f:Row→State) := ∏ j,minor (f j) ^ loss (f j)
theorem keep_zero (s:State):loss (keep 0 s)=0:=by
  unfold keep
  split
  · rename_i h
    unfold minor at h
    omega
  · rfl
theorem step_factor (s:State) (u:Nat) :
    minor (keep (u+1) s) ^ loss (keep (u+1) s) * (u+1)^loss (keep u s) =
      minor (keep u s) ^ loss (keep u s) * (u+1)^loss (keep (u+1) s):=by
  by_cases h:loss s=0∨minor s≤u
  · have h':loss s=0∨minor s≤u+1:=by omega
    rw [keep,keep,ite_eq_left h,ite_eq_left h']
  rw [keep,keep,ite_eq_right h]
  split
  · rename_i h'
    rw [show minor s=u+1 by omega,show loss idle=0 by rfl,pow_zero,pow_zero,mul_one,one_mul]
  · rfl
theorem step_factors (f:Row→State) (u:Nat) :
    factors (stage f (u+1)) * (u+1)^total (stage f u) =
      factors (stage f u) * (u+1)^total (stage f (u+1)):=by
  simp only [factors,total,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => step_factor _ _
variable {H C:Type} {k:Nat}
theorem stage_valid [Field H] (B:BasisRows H k) (f:Row→State) (hv:valid B f)
    (u:Nat):valid B (stage f u):=by
  refine ⟨hv.1,?_⟩
  intro j i hi
  unfold stage keep at hi
  split at hi
  · exact hv.2 j i hi
  · exact False.elim (notMem_empty i hi)
theorem stage_all [Field H] (hk:k≤24) (B:BasisRows H k) (f:Row→State)
    (hv:valid B f):stage f k=f:=by
  funext j
  have h:labels (f j) ⊆ active hk:=fun i hi => mem_Iic.mpr (hv.2 j i hi)
  have h':=card_le_card h
  rw [active_card] at h'
  unfold stage keep
  apply ite_eq_left
  have hl:loss (f j)≤(labels (f j)).card - 1:=(f j).property.2
  unfold minor rank
  omega
namespace Data
variable (D:Data C)
theorem accumulated {S:Nat→Finset C} {f:Row→State} {N:Nat}
    (h₀:D.mass 1 (S 0)≤1)
    (hstep : ∀ u < k,D.Cuts (u+1) (S u) (S (u+1)))
    (hdim : ∀ u < k,∀ c∈S u,D.dim c + total (stage f u)≤N)
    (u:Nat) (hu:u≤k) :
    D.mass (max 1 u) (S u) * (max 1 u)^total (stage f u) ≤
      factors (stage f u) * (max 1 u)^N:=by
  induction u with
  | zero =>
    simpa only [max_eq_left (Nat.zero_le 1),one_pow,mul_one,factors,stage,keep_zero,
      pow_zero,prod_const_one] using h₀
  | succ u ih =>
    rw [max_eq_right (Nat.succ_pos u)]
    have hm:=D.switch (show 0 < max 1 u by omega) (show max 1 u≤u+1 by omega)
      (hdim u hu) (ih (by omega))
    have hh:=D.cuts_mass (Nat.succ_pos u) (hstep u hu)
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.succ_pos u) (total (stage f u)))
    rw [mul_right_comm,mul_right_comm (factors _),step_factors,mul_right_comm (factors _)]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hh).trans hm)
theorem terminal {S:Nat→Finset C} {f:Row→State} {N q g:Nat}
    (hk:2≤k) (hq:k≤q) (hf:stage f k=f)
    (h₀:D.mass 1 (S 0)≤1)
    (hstep : ∀ u < k,D.Cuts (u+1) (S u) (S (u+1)))
    (hdim : ∀ u < k,∀ c∈S u,D.dim c + total (stage f u)≤N)
    (hlast : ∀ c∈S k,D.dim c + (g + total f)≤N) :
    D.mass q (S k) * q^(g + total f)≤factors f * k^g * q^N:=by
  have hm:=D.accumulated h₀ hstep hdim k le_rfl
  rw [hf,max_eq_right (by omega:1≤k)] at hm
  apply D.switch (by omega:0 < k) hq hlast
  rw [pow_add,mul_comm (k^g),← mul_assoc,mul_right_comm (factors f)]
  exact Nat.mul_le_mul_right _ hm
end Data
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECWeights
section SourceQuadECProjective
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {H E:Type} [Field H] [Field E] {k:Nat}
abbrev Tuple (H:Type) (k:Nat):=Fin k→Scalar H
abbrev Coordinates (E:Type) (k:Nat):=(Fin k→Fin 65536)→E
def plucker (D:Alternating E k) (d:Tuple E k):Coordinates E k :=
  fun a => D.form (fun i t => d t (a i))
def budget (k:Nat):=k * (65536-k)
structure Series (Q:OuterEnd.Domain E) (hk:k≤24) where
  D:Alternating E k
  columnsAt:Tuple E k→Row→Nat→Square E k
  constant : ∀ d j,columnsAt d j 0=columns Q hk d j
  v:Row→Nat→E
  unit : ∀ j,v j 0≠0
  coeff:Row→Nat→Coordinates E k →ₗ[E] E
  expansion : ∀ d j m,coefficient D (columnsAt d j) m =
    ∑ i∈range (m+1),coeff j i (plucker D d) * v j (m-i)
variable {Q:OuterEnd.Domain E} {hk:k≤24}
namespace Series
variable (W:Series Q hk)
def orders (d:Tuple E k) (a:Row→Nat) :=
  ∀ j,vanishes (fun m => W.coeff j m (plucker W.D d)) (a j)
def zeroBound:Prop :=
  ∀ d,LinearIndependent E d → ∀ a,W.orders d a → ∑ j,a j≤budget k
def inSpan (U:Set (Tuple E k)) (d:Tuple E k):Prop :=
  ∀ L:Coordinates E k →ₗ[E] E,
    (∀ x∈U,L (plucker W.D x)=0)→L (plucker W.D d)=0
def meets (U:Set (Tuple E k)) (b:Nat) :=
  ∀ l:Fin (b-k*k)→Row × Nat,∃ d,LinearIndependent E d∧W.inSpan U d ∧
    ∀ i,W.coeff (l i).1 (l i).2 (plucker W.D d)=0
theorem codimension (hz:W.zeroBound) (U:Set (Tuple E k)) {b:Nat} (hm:W.meets U b)
    (a:Row→Nat) (hu : ∀ x∈U,W.orders x a) :
    b + ∑ j,a j≤k*65536:=by
  let n:=b - k*k
  let a':=fun j:Row => a j + (if j=0 then n else 0)
  obtain ⟨d,hd,hs,he⟩:=hm (fun i => (0,a 0 + i.val))
  have hw:W.orders d a':=by
    intro j m h
    by_cases hlt:m < a j
    · exact hs (W.coeff j m) (fun x hx => hu x hx j m hlt)
    · unfold a' at h
      split at h
      · rename_i hj
        subst j
        let i:Fin (b-k*k):=⟨m - a 0,by unfold n at h; omega⟩
        have hi:a 0 + i.val=m:=by dsimp [i]; omega
        simpa only [hi] using he i
      · omega
  have h:=hz d hd _ hw
  have hb:budget k + k*k=k*65536:=by
    unfold budget
    rw [← mul_add,Nat.sub_add_cancel (by omega)]
  simp only [a',sum_add_distrib,sum_ite_eq',mem_univ,ite_true,n] at h
  omega
theorem rank_codim [Fintype E] [DecidableEq E] (hz:W.zeroBound)
    (U:Set (Tuple E k)) {b:Nat} (hm:W.meets U b)
    (B:BasisRows E k) (f:Row→State) (hv:valid B f)
    (hu : ∀ x∈U,x∈locus (OuterEnd.entry Q) B f):b + (gain B f + total f)≤k*65536:=by
  rw [total,← forced_total]
  apply W.codimension hz U hm
  intro x hx
  exact normalized_vanishes Q hk B f hv x (hu x hx) W.D (W.columnsAt x) (W.constant x)
    W.v (fun j m => W.coeff j m (plucker W.D x)) W.unit (W.expansion x)
end Series
def mapped (e:H →+* E) (B:BasisRows H k):BasisRows E k :=
  fun j i t => e (B j i t)
theorem mapped_gain [DecidableEq H] [DecidableEq E] (e:H →+* E) (B:BasisRows H k)
    (f:Row→State):gain (mapped e B) f=gain B f:=by
  have he (j l:Row):mapped e B j=mapped e B l↔B j=B l:=by
    constructor
    · exact fun h => funext fun i => funext fun t => e.injective (congrFun (congrFun h i) t)
    · intro h
      funext i t
      exact congrArg e (congrFun (congrFun h i) t)
  unfold gain
  apply sum_congr rfl
  intro i _
  simp only [he i (i+1)]
theorem mapped_independent [Fintype H] [Fintype E] (e:H →+* E)
    (B:BasisRows H k) (j:Row) (hb:LinearIndependent H (B j)) :
    LinearIndependent E (mapped e B j):=by
  let g:Coeff H k→Coeff H k:=fun a => ∑ t,a t • B j t
  have hi:Function.Injective g :=
    fun a b h => funext (Fintype.linearIndependent_iffₛ.mp hb a b h)
  have hsur:=((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,rfl⟩).2
  choose c hc using fun i:Fin k => hsur (Pi.single i 1)
  let G:Coeff E k→Coeff E k:=fun a => ∑ t,a t • mapped e B j t
  have hu (i:Fin k):G (fun t => e (c i t))=Pi.single i 1:=by
    funext r
    have h:=congrArg e (congrFun (hc i) r)
    simpa [g,G,Finset.sum_apply,Pi.single_apply,mapped,apply_ite e] using h
  have hg:Function.Surjective G:=by
    intro x
    refine ⟨∑ i,x i • (fun t => e (c i t):Coeff E k),?_⟩
    have hh:G (∑ i,x i • (fun t => e (c i t):Coeff E k)) =
        ∑ i,x i • G (fun t => e (c i t)):=by
      simp only [G,Finset.sum_apply,Pi.smul_apply,sum_smul,smul_sum,smul_assoc]
      rw [sum_comm]
    rw [hh]
    funext r
    simp [hu,Finset.sum_apply,Pi.single_apply]
  have hin:=((Fintype.bijective_iff_surjective_and_card G).mpr ⟨hg,rfl⟩).1
  rw [Fintype.linearIndependent_iffₛ]
  exact fun a b h => congrFun (hin h)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECProjective
section SourceQuadECSections
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High
open scoped Classical NNReal
noncomputable section
set_option maxRecDepth 4096
variable {H E C:Type} [Field H] [Field E] [Fintype H] [Fintype E]
variable {k:Nat} {hk:k≤24} {P:OuterEnd.Domain H} {Q:OuterEnd.Domain E}
def rationalPoints (e:H →+* E) (U:C→Set (Tuple E k)) (c:C):Finset (Tuple H k) :=
  univ.filter fun x => (fun i j => e (x i j))∈U c
structure Sections [DecidableEq H] (P:OuterEnd.Domain H) (B:BasisRows H k) (f:Row→State)
    (e:H →+* E) (W:Series Q hk) (D:Data C) where
  points : ∀ j,Q.point j=e (P.point j)
  eval : ∀ (x:Scalar H) j,Window.value Q (fun i => e (x i)) j=e (Window.value P x j)
  U:C→Set (Tuple E k)
  S:Nat→Finset C
  root:C
  start:S 0={root}
  affine:D.deg root=1
  cut : ∀ u < k,D.Cuts (u+1) (S u) (S (u+1))
  slices:D.Slicing (rationalPoints e U) (Fintype.card H)
  cover:locus (OuterEnd.entry P) B f ⊆ (S k).biUnion (rationalPoints e U)
  constrained : ∀ u≤k,∀ c∈S u,∀ x∈U c,x∈locus (OuterEnd.entry Q) (mapped e B) (stage f u)
  linear : ∀ u≤k,∀ c∈S u,W.meets (U c) (D.dim c)
variable [DecidableEq H] {B:BasisRows H k} {f:Row→State} {e:H →+* E}
variable {W:Series Q hk} {D:Data C}
theorem Sections.dimension (L:Sections P B f e W D) (hz:W.zeroBound)
    (hv:valid B f) (u:Nat) (hu:u≤k) (c:C) (hc:c∈L.S u) :
    D.dim c + (gain B (stage f u) + total (stage f u))≤k*65536:=by
  have hb:valid (mapped e B) (stage f u) :=
    ⟨fun j => mapped_independent e B j (hv.1 j),(stage_valid B f hv u).2⟩
  have ht:=W.rank_codim hz _ (L.linear u hu c hc) _ _ hb (L.constrained u hu c hc)
  rwa [mapped_gain] at ht
theorem Sections.count (L:Sections P B f e W D) (hz:W.zeroBound)
    (h₂:2≤k) (hv:valid B f) (hq:Fintype.card H=2^32) :
    (locus (OuterEnd.entry P) B f).card * (2^32)^(gain B f + total f) ≤
      factors f * k^gain B f * (2^32)^(k*65536):=by
  have h₀:D.mass 1 (L.S 0)≤1:=by
    simp [Data.mass,L.start,L.affine]
  have hb:(locus (OuterEnd.entry P) B f).card≤D.mass (Fintype.card H) (L.S k):=by
    apply ((card_le_card L.cover).trans card_biUnion_le).trans
    exact sum_le_sum fun c _ => D.rational Fintype.card_pos L.slices c
  have hq':k≤Fintype.card H:=hq.symm ▸ hk.trans (show 24≤2^32 by decide)
  rw [← hq]
  apply (Nat.mul_le_mul_right _ hb).trans
  refine D.terminal h₂ hq' (stage_all hk B f hv) h₀ L.cut ?_ ?_
  · intro u hu c hc
    have:=L.dimension hz hv u hu.le c hc
    omega
  · intro c hc
    have ht:=L.dimension hz hv k le_rfl c hc
    rwa [stage_all hk B f hv] at ht
theorem scale {a b g s k:Nat}
    (h:a * (2^32)^(g+s)≤b * k^g * (2^32)^(k*65536)) :
    (a:ℝ≥0)≤2^(32*(k*65536)) * (b * (k / 2^32:ℝ≥0)^g / (2^32)^s):=by
  have h':(a:ℝ≥0) * (2^32)^(g+s) ≤
      (b:ℝ≥0) * (k:ℝ≥0)^g * (2^32)^(k*65536):=by exact_mod_cast h
  rw [div_pow,← mul_div_assoc (b:ℝ≥0),div_div,← pow_add,pow_mul]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm (((2:ℝ≥0)^32)^(k*65536))]
  exact h'
theorem factors_cast (f:Row→State) :
    (factors f:ℝ≥0) = ∏ j,degree (rank (f j)) (loss (f j)):=by
  simp only [factors,Nat.cast_prod,Nat.cast_pow,degree,minor]
def hasSections (P:OuterEnd.Domain H):Prop :=
  ∀ {k:Nat},2≤k → ∀ hk:k≤24,∀ (B:BasisRows H k) (f:Row→State),
    valid B f→(∃ j,0 < loss (f j)) →
    ∃ (K A:Type) (_:Field K) (_:Fintype K) (i:H →+* K)
      (R:OuterEnd.Domain K) (F:Series R hk) (M:Data A),
        F.zeroBound∧Nonempty (Sections P B f i F M)
theorem estimate_of_sections (hq:Fintype.card H=2^32) (h:hasSections P) :
    estimate (OuterEnd.entry P):=by
  intro k h₂ hk B f hv hf
  obtain ⟨K,A,iK,fK,i,R,F,M,hz,⟨L⟩⟩:=h h₂ hk B f hv hf
  have ht:=scale (L.count hz h₂ hv hq)
  rwa [factors_cast,total] at ht
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSections
section SourceQuadECOrbit
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E:Type} [Field E]
section Chord
variable [CharP E 2]
theorem twice_zero:(2:E)=0:=by
  exact_mod_cast CharP.cast_eq_zero E 2
theorem twice (a:E):a + a=0:=by rw [← two_mul,twice_zero,zero_mul]
def onCurve (β x y:E):=y^2 + x*y=x^3 + β
def chord (x y t z:E) :=
  let u:=(y+z)/(x+t)
  u^2 + u + x + t
theorem reverse_onCurve {β t z:E} (h:onCurve β t z):onCurve β t (z+t):=by
  unfold onCurve at *
  rw [show (z+t)^2+t*(z+t)=z^2 + t*z + 2*(z*t+t^2) by ring,
    twice_zero,zero_mul,add_zero,h]
theorem chord_eq {β x y t z:E} (h:onCurve β x y) (g:onCurve β t z)
    (hne:x+t≠0) :
    (x+t)^2 * chord x y t z=y*t + z*x + x*t*(x+t):=by
  let l:=(y+z)/(x+t)
  have hl:(x+t) * l=y+z:=mul_div_cancel₀ _ hne
  change (x+t)^2 * (l^2+l+x+t)=_
  calc
    _=((x+t)*l)^2 + ((x+t)*l)*(x+t) + (x+t)^3:=by ring
    _=(y^2+x*y-x^3) + (z^2+t*z-t^3) + (y*t+z*x+x*t*(x+t)) +
        2*(y*z+x^3+t^3+x^2*t+x*t^2):=by rw [hl]; ring
    _=_:=by
      unfold onCurve at h g
      rw [h,g,add_sub_cancel_left,add_sub_cancel_left,twice,zero_add,twice_zero,zero_mul,add_zero]
theorem chord_pair {β x y t z:E} (h:onCurve β x y) (g:onCurve β t z)
    (hne:x+t≠0) :
    (x+t)^2 * (chord x y t z + chord x y t (z+t))=x*t ∧
    (x+t)^2 * (chord x y t z * chord x y t (z+t))=(x*t)^2 + β:=by
  have h₁:=chord_eq h g hne
  have h₂:=chord_eq h (reverse_onCurve g) hne
  let a:=y*t+z*x+x*t*(x+t)
  have hn:(x+t)^2 * chord x y t (z+t)=a + x*t:=by rw [h₂]; unfold a; ring
  constructor
  · rw [mul_add,hn,h₁,← add_assoc,show y*t+z*x+x*t*(x+t)=a by rfl,twice,zero_add]
  · apply mul_left_cancel₀ (pow_ne_zero 2 hne)
    rw [← mul_assoc,mul_mul_mul_comm,h₁,hn]
    calc
      _=(y^2+x*y-x^3) * t^2 + (z^2+t*z-t^3) * x^2 +
          (x+t)^2 * (x*t)^2 + 2 * (y*t*z*x+(y*t+z*x)*x*t*(x+t)+(x*t)^2*(x+t)):=by
        unfold a
        ring
      _=_:=by
        unfold onCurve at h g
        rw [h,g,add_sub_cancel_left,add_sub_cancel_left,twice_zero,zero_mul,add_zero]
        rw [show β*t^2 + β*x^2 + (x+t)^2*(x*t)^2 =
          (x+t)^2*((x*t)^2+β) - 2*β*x*t by ring,twice_zero,zero_mul,zero_mul,zero_mul,sub_zero]
end Chord
def site (j:Row):Nat:=1 + 1024*j.val
def center (k:Nat) (j:Row):=1 + 512*(2*j.val + k + 1)
def offset (k i:Nat):=512*(k-1-2*i)
theorem center_mod (k:Nat) (j:Row):center k j % 4294967296≠0:=by
  unfold center
  omega
theorem center_distinct (k:Nat) (i j:Row) :
    center k i % 4294967296=center k j % 4294967296 ∨
      (center k i + center k j) % 4294967296=0→i=j:=by
  unfold center
  intro h
  exact Fin.ext (by omega)
private theorem shift_bounds {k:Nat} (hk:k≤24) (i:Fin (k/2)) :
    k-1-2*i.val < 24 ∧ 0 < k-1-2*i.val := by
  have h : 2*i.val < k-1 := by omega
  exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega), Nat.sub_pos_of_lt h⟩
private theorem shift_positions {k:Nat} (i:Fin (k/2)) (j:Nat) :
    2*(j+i.val)+(k-1-2*i.val)=2*j+k-1 ∧
    (2*j+k-1)+(k-1-2*i.val)=2*(j+(k-1-i.val)) := by
  have h:2*i.val ≤ k-1 := by omega
  rw [Nat.mul_add,Nat.add_assoc,Nat.add_sub_of_le h]
  omega
theorem offset_mod {k:Nat} (hk:k≤24) (i:Fin (k/2)) :
    offset k i.val % 4294967296≠0:=by
  have h:=shift_bounds hk i
  unfold offset
  rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h.1 (by decide:0<512)) (by decide))]
  exact Nat.ne_of_gt (Nat.mul_pos (by decide) h.2)
theorem center_ne_offset (k:Nat) (j:Row) (i:Nat) :
    center k j % 4294967296≠offset k i % 4294967296 ∧
    (center k j + offset k i) % 4294967296≠0:=by
  unfold center offset
  omega
private theorem site_reduce (x:Nat) :
    1 + 1024*(x%4194304) = (1+1024*x)%4294967296 := by
  omega
theorem left_label {k:Nat} (hk:k≤24) (j:Row) (i:Fin (k/2)) :
    site (nextRow j ⟨i.val,by omega⟩)=(center k j - offset k i.val) % 4294967296:=by
  refine (site_reduce (j.val+i.val+1)).trans (congrArg (· % 4294967296) ?_)
  have h:2*i.val ≤ k-1 := by omega
  unfold center offset
  apply Eq.symm
  apply Nat.sub_eq_of_eq_add
  rw [Nat.add_assoc 1,show 1024 = 512*2 from rfl,Nat.mul_assoc,← Nat.mul_add]
  exact congrArg (1+·) (congrArg (512*·) (by omega))
theorem right_label {k:Nat} (hk:k≤24) (j:Row) (i:Fin (k/2)) :
    site (nextRow j ⟨k-1-i.val,by omega⟩)=(center k j + offset k i.val) % 4294967296:=by
  refine (site_reduce (j.val+(k-1-i.val)+1)).trans (congrArg (· % 4294967296) ?_)
  unfold center offset
  rw [Nat.add_assoc 1,← Nat.mul_add,show 1024=512*2 from rfl,Nat.mul_assoc]
  have h:2*i.val ≤ k-1 := by omega
  exact congrArg (1+·) (congrArg (512*·) (by omega))
theorem middle_label {k:Nat} (hk:k≤24) (ho:k%2=1) (j:Row) :
    site (nextRow j ⟨k/2,by omega⟩)=center k j % 4294967296:=by
  refine (site_reduce (j.val+k/2+1)).trans (congrArg (· % 4294967296) ?_)
  unfold center
  omega
structure Orbit (Q:OuterEnd.Domain E) where
  β:E
  x:Nat→E
  y:Nat→E
  sample : ∀ j,Q.point j=x (site j)
  curve : ∀ a,a % 4294967296≠0→ onCurve β (x (a % 4294967296)) (y (a % 4294967296))
  equal : ∀ a b,a % 4294967296≠0→b % 4294967296≠0 →
    x (a % 4294967296)=x (b % 4294967296) →
      a % 4294967296=b % 4294967296∨(a+b) % 4294967296=0
  add : ∀ a b,b < a→a % 4294967296≠0→b % 4294967296≠0 →
    x (a % 4294967296)≠x (b % 4294967296) →
      let X:=x (a % 4294967296)
      let Y:=y (a % 4294967296)
      let T:=x (b % 4294967296)
      let Z:=y (b % 4294967296)
      x ((a+b) % 4294967296)=chord X Y T Z ∧
      x ((a-b) % 4294967296)=chord X Y T (Z+T)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECOrbit
section SourceQuadECPairs
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Polynomial Finset Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E:Type} [Field E]
def bounded (p:E[X][X]) (n:Nat) := ∀ j,(p.coeff j).natDegree≤n
theorem bounded_monomial {a:E[X]} {n:Nat} (h:a.natDegree≤n) (i:Nat) :
    bounded (C a * X^i) n:=by
  intro j
  rw [coeff_C_mul_X_pow]
  split
  · exact h
  · simp
theorem bounded_one:bounded (1:E[X][X]) 0:=by
  intro j
  rw [coeff_one]
  split <;> simp
theorem bounded_mul {p q:E[X][X]} {m n:Nat} (hp:bounded p m) (hq:bounded q n) :
    bounded (p*q) (m+n):=by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun j _ => natDegree_mul_le.trans (Nat.add_le_add (hp j.1) (hq j.2))
theorem bounded_prod {A:Type} (s:Finset A) (p:A→E[X][X]) (n:Nat)
    (hp : ∀ i,bounded (p i) n):bounded (∏ i∈s,p i) (s.card*n):=by
  induction s using Finset.induction_on with
  | empty => simpa using (bounded_one (E:=E))
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    exact bounded_mul (hp i) ih
def quad (β t:E):E[X][X] :=
  C ((X+C t)^2) * X^2 - C (X*C t) * X + C ((X*C t)^2 + C β)
theorem quad_bounded (β t:E):bounded (quad β t) 2:=by
  have h:((X:E[X])*C t).natDegree≤1 :=
    natDegree_mul_le.trans (by simp)
  have h':((X:E[X])+C t).natDegree≤1 :=
    (natDegree_add_le _ _).trans (by simp)
  have a:=bounded_monomial (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h')) 2
  have b:=bounded_monomial (h.trans (show 1≤2 by decide)) 1
  have c:((X*C t)^2 + C β).natDegree≤2:=by
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_pow_le.trans (Nat.mul_le_mul_left 2 h)) (by simp)
  have d:=bounded_monomial c 0
  simp only [pow_zero,pow_one,mul_one] at a b d
  intro j
  rw [quad,coeff_add,coeff_sub]
  exact (natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (a j) (b j))) (d j))
theorem single_bounded:bounded (X - C X:E[X][X]) 1:=by
  have a:=bounded_monomial (show (1:E[X]).natDegree≤1 by simp) 1
  have b:=bounded_monomial (show (X:E[X]).natDegree≤1 by simp) 0
  simp only [pow_zero,pow_one,map_one,mul_one,one_mul] at a b
  intro j
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (a j) (b j))
theorem factor_quad {β t x l r:E} (hs:(x+t)^2 * (r+l)=x*t)
    (hp:(x+t)^2 * (r*l)=(x*t)^2+β) :
    (quad β t).map (evalRingHom x) =
      C ((x+t)^2) * ((X - C r)*(X - C l)):=by
  simp only [quad,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,map_C,coe_evalRingHom,eval_pow,eval_mul,eval_add,eval_C,eval_X]
  have he:C ((x+t)^2) * (C r + C l)=C (x*t):=by rw [← map_add,← map_mul,hs]
  have he':C ((x+t)^2) * (C r * C l)=C ((x*t)^2+β):=by rw [← map_mul,← map_mul,hp]
  rw [show (X-C r)*(X-C l)=X^2 - (C r+C l)*X+C r*C l by ring,
    mul_add,mul_sub,← mul_assoc _ (C r+C l) X,he,he']
namespace Orbit
variable {Q:OuterEnd.Domain E} (O:Orbit Q) {k:Nat}
def midpoint (k:Nat) (j:Row):=O.x (center k j % 4294967296)
def shift (k:Nat) (i:Fin (k/2)):=O.x (offset k i.val % 4294967296)
theorem midpoint_injective (k:Nat):Function.Injective (O.midpoint k) :=
  fun i j h => center_distinct k i j (O.equal _ _ (center_mod k i) (center_mod k j) h)
theorem different (hk:k≤24) (j:Row) (i:Fin (k/2)) :
    O.midpoint k j≠O.shift k i:=by
  intro he
  obtain ⟨h₁,h₂⟩:=center_ne_offset k j i.val
  exact (O.equal _ _ (center_mod k j) (offset_mod hk i) he).elim h₁ h₂
def blockPoly (k:Nat):E[X][X] :=
  (if k%2=1 then X-C X else 1) * ∏ i:Fin (k/2),quad O.β (O.shift k i)
theorem block_bounded (k:Nat):bounded (O.blockPoly k) k:=by
  have h:=bounded_prod univ (fun i => quad O.β (O.shift k i)) 2
    (fun i => quad_bounded _ _)
  rw [card_univ,Fintype.card_fin] at h
  have hc:bounded (if k%2=1 then X-C X else 1:E[X][X]) (k%2):=by
    split
    · rename_i hi
      rw [hi]
      exact single_bounded
    · rw [show k%2=0 by omega]
      exact bounded_one
  have ht:=bounded_mul hc h
  rw [show k%2 + k/2*2=k by omega] at ht
  exact ht
variable [CharP E 2]
theorem denominator (hk:k≤24) (j:Row) (i:Fin (k/2)) :
    O.midpoint k j + O.shift k i≠0:=by
  intro h
  exact O.different hk j i (add_right_cancel (h.trans (twice _).symm))
theorem paired (hk:k≤24) (j:Row) (i:Fin (k/2)) :
    (quad O.β (O.shift k i)).map (evalRingHom (O.midpoint k j)) =
      C ((O.midpoint k j + O.shift k i)^2) *
        ((X - C (Q.point (nextRow j ⟨k-1-i.val,by omega⟩))) *
          (X - C (Q.point (nextRow j ⟨i.val,by omega⟩)))):=by
  have h:=O.curve _ (center_mod k j)
  have g:=O.curve _ (offset_mod hk i)
  have hh:=chord_pair h g (O.denominator hk j i)
  have he:=O.add (center k j) (offset k i.val) (by unfold center offset; omega)
    (center_mod k j) (offset_mod hk i) (O.different hk j i)
  rw [O.sample,O.sample,right_label hk j i,left_label hk j i,he.1,he.2]
  exact factor_quad hh.1 hh.2
theorem denom_nonzero (hk:k≤24) (j:Row) :
    (∏ i:Fin (k/2),(O.midpoint k j + O.shift k i)^2)≠0 :=
  prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (O.denominator hk j i)
end Orbit
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECPairs
section SourceQuadECResultant
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E:Type} [Field E] {k:Nat}
theorem paired_product {M:Type} [CommMonoid M] (f:Nat→M) (k:Nat) :
    (∏ i∈range k,f i) =
      (if k%2=1 then f (k/2) else 1) *
        ∏ i:Fin (k/2),(f (k-1-i.val) * f i.val):=by
  let m:=k/2
  have he:(∏ i∈range k,f i)=(∏ i∈range (k-m),f i) *
      ∏ i∈range m,f (k-1-i):=by
    have h:=prod_range_add f (k-m) m
    rw [show (k-m)+m=k by dsimp [m]; omega] at h
    rw [h,← prod_range_reflect (fun i => f (k-m+i)) m]
    apply congrArg (_ * ·)
    refine prod_congr rfl fun j hj => congrArg f ?_
    rw [mem_range] at hj
    dsimp [m] at *
    omega
  rw [he,prod_mul_distrib,Fin.prod_univ_eq_prod_range (fun i => f (k-1-i)),
    Fin.prod_univ_eq_prod_range f]
  dsimp [m]
  split
  · rw [show k-k/2=k/2+1 by omega,prod_range_succ]
    ac_rfl
  · rw [show k-k/2=k/2 by omega,one_mul,mul_comm]
namespace Orbit
variable {Q:OuterEnd.Domain E} (O:Orbit Q)
def linear (Q:OuterEnd.Domain E) (j:Row) (i:Nat):E[X] :=
  X - C (Q.point ⟨(j.val+i+1)%4194304,by omega⟩)
theorem block_map [CharP E 2] (hk:k≤24) (j:Row) :
    (O.blockPoly k).map (evalRingHom (O.midpoint k j)) =
      C (∏ i:Fin (k/2),(O.midpoint k j + O.shift k i)^2) *
        ∏ i∈range k,linear Q j i:=by
  have h:(if k%2=1 then X-C X else 1:E[X][X]).map (evalRingHom (O.midpoint k j)) =
      (if k%2=1 then linear Q j (k/2) else 1):=by
    split
    · rename_i ho
      change _=X-C (Q.point (nextRow j ⟨k/2,by omega⟩))
      rw [O.sample,middle_label hk ho]
      simp [midpoint]
    · simp
  have he (i:Fin (k/2)) :
      (quad O.β (O.shift k i)).map (evalRingHom (O.midpoint k j)) =
        C ((O.midpoint k j + O.shift k i)^2) *
          (linear Q j (k-1-i.val) * linear Q j i.val):=O.paired hk j i
  rw [blockPoly,Polynomial.map_mul,h,Polynomial.map_prod,paired_product (linear Q j)]
  simp only [he,prod_mul_distrib,_root_.map_prod]
  ac_rfl
abbrev Columns (k:Nat):=(Fin k→Fin 65536) × (Fin (65536-k)→Fin 65536)
def selections (k:Nat):Finset (Columns k) :=
  univ.filter fun p => Function.Injective (Sum.elim p.1 p.2)
def minorTerm (d:Tuple E k) (p:Columns k):E[X] :=
  C (∏ i,(Q.poly (d i)).coeff (p.1 i).val) *
    ∏ i:Fin (65536-k),((O.blockPoly k) * X^i.val).coeff (p.2 i).val
def augmented (d:Tuple E k):E[X] := ∑ p∈selections k,O.minorTerm d p
theorem degree_bound (d:Tuple E k):(O.augmented d).natDegree≤budget k:=by
  apply natDegree_sum_le_of_forall_le
  intro p _
  unfold minorTerm
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  apply (sum_le_card_nsmul _ _ k ?_).trans
  · rw [card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
    exact le_rfl
  · intro i _
    rw [coeff_mul_X_pow']
    split
    · exact O.block_bounded k _
    · simp
def taylor (p:E[X]) (x:E) (i:Nat):=(p.comp (X+C x)).coeff i
theorem root_budget (g:Row→E) (hinj:Function.Injective g)
    {p:E[X]} (hp:p≠0) (a:Row→Nat)
    (h : ∀ j,vanishes (taylor p (g j)) (a j)) :
    ∑ j,a j≤p.natDegree:=by
  have he (j:Row):a j≤Multiset.count (g j) p.roots:=by
    rw [count_roots,le_rootMultiplicity_iff hp,X_sub_C_pow_dvd_iff,X_pow_dvd_iff]
    exact h j
  apply (sum_le_sum fun j _ => he j).trans
  rw [← sum_image (f:=fun x => Multiset.count x p.roots) hinj.injOn]
  let U:=(univ.image g)∪p.roots.toFinset
  apply (sum_le_sum_of_subset (show univ.image g ⊆ U from subset_union_left)).trans
  have hz : ∀ x∈U,x∉p.roots.toFinset→Multiset.count x p.roots=0 :=
    fun x _ hx => Multiset.count_eq_zero.mpr (fun h => hx (Multiset.mem_toFinset.mpr h))
  rw [← sum_subset (show p.roots.toFinset ⊆ U from subset_union_right) hz,
    Multiset.toFinset_sum_count_eq]
  exact card_roots' _
variable {hk:k≤24}
def represents (W:Series Q hk) :=
  ∀ d j n,W.coeff j n (plucker W.D d)=taylor (O.augmented d) (O.midpoint k j) n
theorem zero_bound (W:Series Q hk) (hr:O.represents W)
    (hne : ∀ d:Tuple E k,LinearIndependent E d→O.augmented d≠0):W.zeroBound:=by
  intro d hd a hu
  apply le_trans _ (O.degree_bound d)
  apply root_budget _ (O.midpoint_injective k) (hne d hd) a
  intro j m hm
  rw [← hr]
  exact hu j m hm
end Orbit
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECResultant
end

-- ProjectedCurveSectionSequence.lean
section
section SourceQuadECMinor
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {I J L:Type} [Fintype I] [Fintype J] [Field L] [CharP L 2]
def perm (A:I→J→L) := ∑ f∈univ.filter (Function.Injective (α:=I) (β:=J)),
  ∏ i,A i (f i)
theorem repeated_perm (A:I→J→L) {a b:I} (hab:a≠b) (he:A a=A b) :
    perm A=0:=by
  let e:=Equiv.swap a b
  have hs (i:I):A (e i)=A i:=by
    by_cases ha:i=a
    · subst i
      simpa [e] using he.symm
    by_cases hb:i=b
    · subst i
      simpa [e] using he
    rw [show e i=i from Equiv.swap_apply_of_ne_of_ne ha hb]
  apply sum_involution (fun f _ => f ∘ e)
  · intro f _
    have ht:=Equiv.prod_comp e (fun i => A i (f i))
    simp only [hs] at ht
    simp only [Function.comp_apply,ht,twice]
  · intro f hf _ h
    have hx:=(mem_filter.mp hf).2 (congrFun h a)
    exact hab (by simpa [e] using hx.symm)
  · exact fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.comp e.injective⟩
  · intro f _
    funext i
    simp [e]
theorem perm_map (A:I→J→L) (w:J→I)
    (hc:Fintype.card I=Fintype.card J) (hz:perm A=0) :
    perm (fun i => A (w i))=0:=by
  by_cases hi:Function.Injective w
  · let e:=Equiv.ofBijective w ((Fintype.bijective_iff_injective_and_card w).mpr ⟨hi,hc.symm⟩)
    have h:perm A=perm (fun i => A (w i)):=by
      apply sum_bij (fun f _ => f ∘ w)
      · exact fun f hf => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.comp hi⟩
      · intro f _ g _ he
        funext i
        obtain ⟨x,rfl⟩:=(show Function.Surjective w from e.surjective) i
        exact congrFun he x
      · intro g hg
        exact ⟨g ∘ e.symm,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2.comp e.symm.injective⟩,
          funext fun i => congrArg g (e.symm_apply_apply i)⟩
      · intro f _
        exact (Equiv.prod_comp e (fun i => A i (f i))).symm
    rwa [← h]
  · unfold Function.Injective at hi
    push Not at hi
    obtain ⟨a,b,hab,hn⟩:=hi
    exact repeated_perm _ hn (congrArg A hab)
theorem perm_mix (A:I→J→L) (B:J→I→L) (hc:Fintype.card I=Fintype.card J)
    (hz:perm A=0) :
    perm (fun i j => ∑ t,B i t * A t j)=0:=by
  unfold perm
  simp only [Fintype.prod_sum (κ:=fun _:J => I)]
  rw [sum_comm]
  apply sum_eq_zero
  intro w _
  simp only [prod_mul_distrib,← mul_sum]
  exact mul_eq_zero_of_right _ (perm_map A w hc hz)
omit [CharP L 2] in
theorem perm_unit :
    perm (fun i j:J => if i=j then (1:L) else 0)=1:=by
  unfold perm
  rw [sum_eq_single_of_mem id (mem_filter.mpr ⟨mem_univ _,Function.injective_id⟩)]
  · simp
  · intro w _ hw
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hw
    exact prod_eq_zero (mem_univ i) (ite_eq_right (Ne.symm hi))
theorem perm_ne_zero [Fintype L] (A:I→J→L) (hc:Fintype.card I=Fintype.card J)
    (h:LinearIndependent L A):perm A≠0:=by
  let mix:=fun a:I→L => ∑ i,a i • A i
  have hi:Function.Injective mix :=
    fun a b he => funext (Fintype.linearIndependent_iffₛ.mp h a b he)
  have hs:=((Fintype.bijective_iff_injective_and_card mix).mpr ⟨hi,by
    rw [Fintype.card_fun,Fintype.card_fun,hc]⟩).2
  choose B hB using fun j:J => hs (fun k => if j=k then 1 else 0)
  intro hz
  have ht:=perm_mix A B hc hz
  have he:(fun i j => ∑ t,B i t * A t j)=(fun i j:J => if i=j then (1:L) else 0):=by
    funext i j
    simpa only [mix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun (hB i) j
  rw [he,perm_unit] at ht
  exact one_ne_zero ht
theorem perm_independent (A:I→J→L) (hn:perm A≠0):LinearIndependent L A:=by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h (f:I→J) :
      ∑ t,a t * ∏ j,(Function.update A i (A t)) j (f j)=0:=by
    have ht : ∀ t,(∏ j,(Function.update A i (A t)) j (f j)) =
        A t (f i) * ∏ j∈univ.erase i,A j (f j):=by
      intro t
      rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
      exact congrArg (_ * ·) (prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (mem_erase.mp hj).1])
    simp only [ht,← mul_assoc,← sum_mul]
    have hzero : ∑ t,a t * A t (f i)=0:=by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun ha (f i)
    rw [hzero,zero_mul]
  have he : ∑ t,a t * perm (Function.update A i (A t))=0:=by
    simp only [perm,mul_sum]
    rw [sum_comm]
    exact sum_eq_zero fun f _ => h f
  rw [sum_eq_single_of_mem i (mem_univ i),Function.update_eq_self] at he
  · exact (mul_eq_zero.mp he).resolve_right hn
  · intro t _ ht
    rw [repeated_perm _ ht,mul_zero]
    rw [Function.update_of_ne ht,Function.update_self]
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECMinor
section SourceQuadECSectionSelect
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
variable {J:Type}
theorem dots {m:Nat} {a b:Fin k→E} (v:Fin m→Fin k→E)
    (h : ∀ j,∑ i,a i * v j i = ∑ i,b i * v j i)
    (c:Fin m→E) :
    ∑ i,a i * (∑ j,c j • v j) i = ∑ i,b i * (∑ j,c j • v j) i:=by
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (a _),
    mul_left_comm (b _)]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ) (f:=fun i j => c j * (b i * v j i))]
  simp only [← mul_sum,h]
theorem select [Fintype E] (x:Fin k→J→E) (hx:LinearIndependent E x) :
    ∃ w:Fin k→J,LinearIndependent E (fun i j => x i (w j)):=by
  cases k with
  | zero => exact ⟨Fin.elim0,linearIndependent_empty_type⟩
  | succ k =>
    let col:=fun j:J => fun i => x i j
    have hgood : ∃ w:Fin (k+1)→J,LinearIndependent E (col ∘ w):=by
      by_contra! hn
      have hbound : ∀ {m} (w:Fin m→J),LinearIndependent E (col ∘ w)→m≤k:=by
        intro m w h
        by_contra! hmk
        exact hn (w ∘ Fin.castLE hmk) (h.comp _ (Fin.castLE_injective hmk))
      obtain ⟨m,hm,v,hv⟩:=span_bound _ _ hbound
      let code:=fun a:Fin (k+1)→E => fun j => ∑ i,a i * v j i
      have hi:Function.Injective code:=by
        intro a b hab
        apply funext
        apply Fintype.linearIndependent_iffₛ.mp hx
        funext j
        obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun E).mp (hv j)
        have ht:=dots (a:=a) (b:=b) v (congrFun hab) c
        rw [hc] at ht
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using ht
      have ht:=Fintype.card_le_of_injective code hi
      simp only [Fintype.card_fun,Fintype.card_fin] at ht
      have:=(Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp ht
      omega
    obtain ⟨w,hw⟩:=hgood
    refine ⟨w,?_⟩
    let mix:=fun a:Fin (k+1)→E => ∑ i,a i • (col ∘ w) i
    have hi:Function.Injective mix :=
      fun _ _ h => funext (Fintype.linearIndependent_iffₛ.mp hw _ _ h)
    have hs:=((Fintype.bijective_iff_injective_and_card mix).mpr ⟨hi,rfl⟩).2
    rw [Fintype.linearIndependent_iffₛ]
    intro a b hab i
    have hd (j) : ∑ t,a t * (col ∘ w) j t = ∑ t,b t * (col ∘ w) j t:=by
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col,Function.comp_apply] using congrFun hab j
    obtain ⟨c,hc⟩:=hs (Pi.single i 1)
    have ht:=dots _ hd c
    unfold mix at hc
    rw [hc] at ht
    simpa [Pi.single_apply] using ht
theorem of_selected {x:Fin k→J→E} (w:Fin k→J)
    (h:LinearIndependent E (fun i j => x i (w j))):LinearIndependent E x :=
  LinearIndependent.of_comp (LinearMap.pi fun j => LinearMap.proj (w j)) h
theorem map_perm (e:H →+* E) (A:Fin k→Fin k→H) :
    perm (fun i j => e (A i j))=e (perm A):=by
  simp only [perm,map_sum,map_prod]
theorem mapped_tuple [Fintype H] [CharP H 2] [CharP E 2]
    (e:H →+* E) (x:Fin k→J→H) (hx:LinearIndependent H x) :
    LinearIndependent E (fun i j => e (x i j)):=by
  obtain ⟨w,hw⟩:=select x hx
  apply of_selected w
  apply perm_independent
  rw [map_perm e (fun i j => x i (w j))]
  exact (map_ne_zero_iff e e.injective).mpr (perm_ne_zero _ rfl hw)
theorem perm_row_mix {T:Type} [Fintype T] (A:T→Fin k→E) (B:Fin k→T→E)
    (hz : ∀ w:Fin k→T,perm (fun i => A (w i))=0) :
    perm (fun i j => ∑ t,B i t * A t j)=0:=by
  unfold perm
  simp only [Fintype.prod_sum (κ:=fun _:Fin k => T)]
  rw [sum_comm]
  apply sum_eq_zero
  intro w _
  simp only [prod_mul_distrib,← mul_sum]
  exact mul_eq_zero_of_right _ (hz w)
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionSelect
section SourceQuadECSectionRank
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
variable (P:OuterEnd.Domain H)
def atRow (j:Row):Fin 25→Row:=Fin.cons j (nextRow j)
def raw (d:Differences H) (j:Row) (s:State) (t:Fin 25) (p:Pairs (labels s)) :=
  value P (difference d p) (atRow j t)
theorem raw_forms (d:Differences H) (j:Row) (s:State) (t:Fin 25) :
    ∃ a:H × Taps H,forms P d j (labels s) a=raw P d j s t:=by
  refine Fin.cases ?_ (fun i => ?_) t
  · refine ⟨(1,0),?_⟩
    funext p
    simp only [forms,one_smul,map_zero,add_zero,raw,atRow,Fin.cons_zero]
    rfl
  · refine ⟨(0,Pi.single i 1),?_⟩
    funext p
    simp [forms,randomColumns,Outer.tail,Window.iterate,Pi.single_apply,mul_ite,raw,atRow]
    rfl
theorem raw_mix (d:Differences H) (j:Row) (s:State) (a:H) (v:Taps H)
    (p:Pairs (labels s)) :
    (a • anchor (OuterEnd.entry P) d j (labels s) + randomColumns (OuterEnd.entry P) d j (labels s) v) p =
      ∑ t,(Fin.cons a v:Fin 25→H) t * raw P d j s t p:=by
  rw [Fin.sum_univ_succ]
  simp only [anchor,randomColumns,Outer.tail,Window.iterate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    raw,atRow,Fin.cons_zero,Fin.cons_succ]
  congr 1
  apply sum_congr rfl
  exact fun _ _ => mul_comm _ _
abbrev MinorIndex (s:State):=(Fin (minor s)→Fin 25) × (Fin (minor s)→Pairs (labels s))
def equation (d:Differences H) (j:Row) (s:State) (a:MinorIndex s) :=
  perm (fun i t => raw P d j s (a.1 i) (a.2 t))
variable [Fintype H] [CharP H 2]
theorem rank_iff (d:Differences H) (j:Row) (s:State) (hs:0 < loss s) :
    rankCondition (OuterEnd.entry P) d j s ↔ ∀ a,equation P d j s a=0:=by
  constructor
  · intro h a
    by_contra hn
    have hi:LinearIndependent H (fun i => raw P d j s (a.1 i)) :=
      of_selected a.2 (perm_independent _ hn)
    choose c hc using fun i => raw_forms P d j s (a.1 i)
    have hmix:LinearIndependent H (fun i => forms P d j (labels s) (c i)):=by
      simp only [hc]
      exact hi
    have ht:=h hs _ (fun i => (c i).1) (fun i => (c i).2) hmix
    unfold minor at ht
    omega
  · intro hz _ m a v hi
    have hl:loss s≤rank s:=s.property.2
    by_contra! hm
    have hsize:minor s≤m:=by unfold minor; omega
    let w:=Fin.castLE hsize
    obtain ⟨u,hu⟩:=select _ (hi.comp w (Fin.castLE_injective hsize))
    apply perm_ne_zero _ rfl hu
    simp only [Function.comp_apply,raw_mix P d j s]
    exact perm_row_mix (fun t i => raw P d j s t (u i))
      (fun i => Fin.cons (a (w i)) (v (w i))) (fun z => hz (z,u))
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionRank
section SourceQuadECSectionLinear
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
open MvPolynomial
abbrev Variable (k:Nat):=Fin k × Fin 65536
abbrev Equation (H:Type) [Field H] (k:Nat):=MvPolynomial (Variable k) H
def lift (e:H →+* E) (x:Tuple H k):Tuple E k:=fun i j => e (x i j)
def run (e:H →+* E) (x:Tuple E k):Equation H k →+* E :=
  eval₂Hom e (fun t => x t.1 t.2)
theorem run_X (e:H →+* E) (x:Tuple E k) (i:Fin k) (j:Fin 65536) :
    run e x (X (i,j))=x i j :=
  eval₂_X _ _ _
theorem run_C (e:H →+* E) (x:Tuple E k) (a:H):run e x (C a)=e a :=
  eval₂Hom_C _ _ _
def atom (H:Type) [Field H] (i:Fin k) (j:Fin 65536):Tuple H k :=
  Pi.single i (Pi.single j 1)
theorem atom_lift (e:H →+* E) (i:Fin k) (j:Fin 65536) :
    lift e (atom H i j)=atom E i j:=by
  funext a b
  by_cases hi:a=i
  · simp [hi,atom,lift,Pi.single_apply,apply_ite e]
  · simp [hi,atom,lift]
theorem expand (x:Tuple E k) : ∑ i,∑ j,x i j • atom E i j=x:=by
  funext a b
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Fintype.sum_eq_single a]
  · simp [atom,Pi.single_apply]
  intro i hi
  apply sum_eq_zero
  intro j _
  simp [atom,Ne.symm hi]
def linear (L:Tuple H k →ₗ[H] H):Equation H k :=
  ∑ i,∑ j,X (i,j) * C (L (atom H i j))
theorem degree_linear (L:Tuple H k →ₗ[H] H):(linear L).totalDegree≤1:=by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro i _
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,totalDegree_X]
theorem run_linear (e:H →+* E) (L:Tuple H k →ₗ[H] H) (M:Tuple E k →ₗ[E] E)
    (h : ∀ x,M (lift e x)=e (L x)) (x:Tuple E k):run e x (linear L)=M x:=by
  simp only [linear,map_sum,map_mul,run_X,run_C,← h,atom_lift]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg M (expand x)
def read (b:Fin k→Fin k→H) (i:Fin 24):Tuple H k →ₗ[H] Scalar H :=
  if h:i.val < k then ∑ t,b ⟨i.val,h⟩ t • LinearMap.proj t else 0
def shifted (b:Fin k→Fin k→H):Fin 25→Tuple H k →ₗ[H] Scalar H :=
  Fin.cons 0 (read b)
theorem shifted_apply (b:Fin k→Fin k→H) (i:Fin 25) (x:Tuple H k) :
    shifted b i x=translate (changeBasis b x) i:=by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [shifted,translate,Fin.cons_succ,read,changeBasis]
    split
    · simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
    · rfl
def entry (P:OuterEnd.Domain H) (B:BasisRows H k) (j:Row) (s:State)
    (t:Fin 25) (p:Pairs (labels s)):Tuple H k →ₗ[H] H :=
  (OuterEnd.entry P (atRow j t)).comp
    (shifted (B j) p.1.val - shifted (B j) p.2.val)
theorem entry_apply (P:OuterEnd.Domain H) (B:BasisRows H k) (j:Row) (s:State)
    (t:Fin 25) (p:Pairs (labels s)) (x:Tuple H k) :
    entry P B j s t p x=raw P (changeBasis (B j) x) j s t p:=by
  simp only [entry,LinearMap.comp_apply,LinearMap.sub_apply,shifted_apply]
  rfl
theorem translated_map (e:H →+* E) (B:BasisRows H k) (j:Row)
    (x:Tuple H k) (i:Fin 25) (z:Fin 65536) :
    translate (changeBasis (mapped e B j) (lift e x)) i z =
      e (translate (changeBasis (B j) x) i z):=by
  refine Fin.cases ?_ (fun t => ?_) i
  · simp [translate]
  · simp only [translate,Fin.cons_succ,changeBasis]
    split
    · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,lift,mapped]
    · simp
theorem run_entry (P:OuterEnd.Domain H) (Q:OuterEnd.Domain E) (e:H →+* E)
    (h : ∀ (x:Scalar H) j,value Q (fun i => e (x i)) j=e (value P x j))
    (B:BasisRows H k) (j:Row) (s:State) (t:Fin 25) (p:Pairs (labels s))
    (x:Tuple E k):run e x (linear (entry P B j s t p)) =
      raw Q (changeBasis (mapped e B j) x) j s t p:=by
  rw [← entry_apply]
  apply run_linear
  intro y
  rw [entry_apply,entry_apply,raw,raw,← h]
  congr 2
  funext i
  simp only [difference,Pi.sub_apply,translated_map,map_sub]
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionLinear
section SourceQuadECSectionMinors
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
open MvPolynomial
variable (P:OuterEnd.Domain H) (B:BasisRows H k) (f:Row→State)
def polynomial (j:Row) (s:State) (a:MinorIndex s):Equation H k :=
  ∑ w∈univ.filter (Function.Injective (α:=Fin (minor s)) (β:=Fin (minor s))),
    ∏ i,linear (entry P B j s (a.1 i) (a.2 (w i)))
theorem degree_polynomial (j:Row) (s:State) (a:MinorIndex s) :
    (polynomial P B j s a).totalDegree≤minor s:=by
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro w _
  apply (totalDegree_finsetProd _ _).trans
  apply (sum_le_sum fun i _ => degree_linear (entry P B j s (a.1 i) (a.2 (w i)))).trans
  simp
theorem run_polynomial (Q:OuterEnd.Domain E) (e:H →+* E)
    (h : ∀ (x:Scalar H) j,value Q (fun i => e (x i)) j=e (value P x j))
    (j:Row) (s:State) (a:MinorIndex s) (x:Tuple E k) :
    run e x (polynomial P B j s a)=equation Q (changeBasis (mapped e B j) x) j s a:=by
  simp only [polynomial,map_sum,map_prod,run_entry P Q e h,equation,perm]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp
abbrev Index (u:Nat):=Σ j:{j:Row // 0 < loss (f j)∧minor (f j)=u},
  MinorIndex (f j.val)
def test (u:Nat) (i:Index f u):Equation H k :=
  polynomial P B i.1.val (f i.1.val) i.2
theorem degree_test (u:Nat) (i:Index f u) :
    (test P B f u i).totalDegree≤u :=
  (degree_polynomial P B _ _ i.2).trans_eq i.1.property.2
variable (Q:OuterEnd.Domain E) (e:H →+* E)
variable (h : ∀ (x:Scalar H) j,value Q (fun i => e (x i)) j=e (value P x j))
include h in
theorem satisfy [Fintype E] [CharP E 2] (x:Tuple E k) (u:Nat)
    (hx:x∈locus (OuterEnd.entry Q) (mapped e B) (stage f u))
    (hz : ∀ i,run e x (test P B f (u+1) i)=0) :
    x∈locus (OuterEnd.entry Q) (mapped e B) (stage f (u+1)):=by
  obtain ⟨hi,hr⟩:=(mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _,hi,?_⟩
  intro j
  by_cases hs:loss (f j)=0∨minor (f j)≤u
  · have ht:loss (f j)=0∨minor (f j)≤u+1:=by omega
    simpa only [stage,keep,ite_eq_left hs,ite_eq_left ht] using hr j
  by_cases ht:loss (f j)=0∨minor (f j)≤u+1
  · have hl:0 < loss (f j):=by omega
    rw [stage,keep,ite_eq_left ht,rank_iff _ _ _ _ hl]
    intro a
    rw [← run_polynomial P B Q e h]
    exact hz ⟨⟨j,hl,by omega⟩,a⟩
  rw [stage,keep,ite_eq_right ht]
  intro hpos
  exact False.elim ((Nat.lt_irrefl 0) hpos)
include h in
theorem rational_zero [Fintype H] [CharP H 2] (x:Tuple H k) (hx:x∈locus (OuterEnd.entry P) B f)
    (u:Nat) (i:Index f u) :
    run e (lift e x) (test P B f u i)=0:=by
  rcases i with ⟨⟨j,hl,_⟩,a⟩
  change run e (lift e x) (polynomial P B j (f j) a)=0
  have hz:=(rank_iff P _ _ _ hl).mp ((mem_filter.mp hx).2.2 j) a
  have he:run e (lift e x) (polynomial P B j (f j) a) =
      e (equation P (changeBasis (B j) x) j (f j) a):=by
    rw [run_polynomial P B Q e h,equation,equation,← map_perm]
    congr 1
    funext i t
    rw [raw,raw,← h]
    congr 2
    funext z
    simp only [difference,Pi.sub_apply,translated_map,map_sub]
  rw [he,hz,map_zero]
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionMinors
section SourceQuadECSectionComponents
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
open MvPolynomial
variable {A:Type} {D:Data A} {e:H →+* E}
structure Components (k:Nat) (e:H →+* E) (D:Data A) where
  U:A→Set (Tuple E k)
  root:A
  top : ∀ x,x∈U root↔LinearIndependent E x
  affine:D.deg root=1
  positive : ∀ c,1≤D.deg c
  simple : ∀ c,D.dim c=0↔(U c).Subsingleton
  intersect : ∀ c (p:Equation H k) d,0 < d→d≤k→p.totalDegree≤d →
    (∃ x∈U c,run e x p≠0) →
    ∃ S,D.proper d c S ∧ ∀ x,(∃ b∈S,x∈U b)↔x∈U c∧run e x p=0
def slice (i:Fin k) (j:Fin 65536) (a:H):Equation H k:=X (i,j) + C (-a)
theorem slice_degree (i:Fin k) (j:Fin 65536) (a:H):(slice i j a).totalDegree≤1 :=
  (totalDegree_add _ _).trans (by rw [totalDegree_X,totalDegree_C]; decide)
theorem slice_iff (i:Fin k) (j:Fin 65536) (a:H) (x:Tuple E k) :
    run e x (slice i j a)=0↔x i j=e a:=by
  rw [slice,map_add,run_X,run_C,map_neg,← sub_eq_add_neg,sub_eq_zero]
variable (L:Components k e D)
theorem variable_coordinate (c:A) (hc:0 < D.dim c) :
    ∃ i j,∀ a:H,∃ z∈L.U c,run e z (slice i j a)≠0:=by
  have hn : ¬(L.U c).Subsingleton:=fun h => hc.ne' ((L.simple c).mpr h)
  obtain ⟨x,hx,y,hy,hne⟩:=Set.not_subsingleton_iff.mp hn
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hi
  refine ⟨i,j,fun a => ?_⟩
  by_cases h:x i j=e a
  · exact ⟨y,hy,fun hz => hj (h.trans ((slice_iff _ _ _ _).mp hz).symm)⟩
  · exact ⟨x,hx,fun hz => h ((slice_iff _ _ _ _).mp hz)⟩
theorem lift_injective:Function.Injective (lift (k:=k) e):=by
  intro x y h
  exact funext fun i => funext fun j => e.injective (congrFun (congrFun h i) j)
variable [Fintype H]
theorem rational_mem (c:A) (x:Tuple H k) :
    x∈rationalPoints e L.U c↔lift e x∈L.U c:=by
  simp only [rationalPoints,mem_filter,mem_univ,true_and]
  rfl
theorem slices (hk:1≤k):D.Slicing (rationalPoints e L.U) (Fintype.card H):=by
  constructor
  · intro c hc
    apply le_trans _ (L.positive c)
    apply card_le_one.mpr
    intro x hx y hy
    exact lift_injective (e:=e) ((L.simple c).mp hc ((rational_mem L c x).mp hx)
      ((rational_mem L c y).mp hy))
  intro c hc
  obtain ⟨i,j,hij⟩:=variable_coordinate L c hc
  choose S hs hv using fun a:H => L.intersect c (slice i j a) 1 (by decide) hk
    (slice_degree _ _ _) (hij a)
  let b:=Fintype.equivFin H
  refine ⟨fun r => S (b.symm r),?_,fun r => hs _⟩
  intro x hx
  simp only [mem_biUnion,mem_univ,true_and]
  refine ⟨b (x i j),?_⟩
  rw [b.symm_apply_apply]
  obtain ⟨a,ha,hy⟩:=(hv (x i j) (lift e x)).mpr
    ⟨(rational_mem L c x).mp hx,(slice_iff _ _ _ _).mpr rfl⟩
  exact ⟨a,ha,(rational_mem L a x).mpr hy⟩
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionComponents
section SourceQuadECSectionSequence
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
variable {A:Type} {D:Data A} {e:H →+* E}
namespace Components
variable (L:Components k e D)
def carrier (S:Finset A) (x:Tuple E k) := ∃ c∈S,x∈L.U c
theorem singleton (d:Nat) (hd:0 < d) (hk:d≤k)
    (p:Equation H k) (hp:p.totalDegree≤d) (c:A) :
    ∃ T,(T ⊆ {c}∨D.proper d c T) ∧
      ∀ x,L.carrier T x↔x∈L.U c∧run e x p=0:=by
  by_cases h : ∃ x∈L.U c,run e x p≠0
  · obtain ⟨T,ht,hv⟩:=L.intersect c p d hd hk hp h
    exact ⟨T,Or.inr ht,hv⟩
  push Not at h
  refine ⟨{c},Or.inl (Subset.refl _),?_⟩
  intro x
  simp only [carrier,mem_singleton,exists_eq_left]
  exact ⟨fun hx => ⟨hx,h x hx⟩,And.left⟩
theorem one (d:Nat) (hd:0 < d) (hk:d≤k)
    (p:Equation H k) (hp:p.totalDegree≤d) (S:Finset A) :
    ∃ T,D.Cuts d S T ∧ ∀ x,L.carrier T x↔L.carrier S x∧run e x p=0:=by
  choose g hg he using L.singleton d hd hk p hp
  refine ⟨S.biUnion g,Data.Cuts.step g (Subset.refl _) (fun c _ => hg c),?_⟩
  intro x
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨c,hc,hca⟩:=mem_biUnion.mp ha
    obtain ⟨hz,ht⟩:=(he c x).mp ⟨a,hca,hx⟩
    exact ⟨⟨c,hc,hz⟩,ht⟩
  · rintro ⟨⟨c,hc,hx⟩,ht⟩
    obtain ⟨a,ha,hz⟩:=(he c x).mpr ⟨hx,ht⟩
    exact ⟨a,mem_biUnion.mpr ⟨c,hc,ha⟩,hz⟩
theorem many {I:Type} (d:Nat) (hd:0 < d) (hk:d≤k)
    (p:I→Equation H k) (hp : ∀ i,(p i).totalDegree≤d) (S:Finset A) (t:Finset I) :
    ∃ T,D.Cuts d S T ∧ ∀ x,L.carrier T x↔L.carrier S x ∧ ∀ i∈t,run e x (p i)=0:=by
  induction t using Finset.induction_on with
  | empty => exact ⟨S,Data.Cuts.refl _,fun x => by simp⟩
  | @insert i t _ ih =>
    obtain ⟨U,hu,he⟩:=ih
    obtain ⟨T,ht,hv⟩:=L.one d hd hk (p i) (hp i) U
    refine ⟨T,Data.Cuts.trans hu ht,fun x => ?_⟩
    rw [hv,he,forall_mem_insert]
    exact ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
variable (P:OuterEnd.Domain H) (B:BasisRows H k) (f:Row→State)
def transition (u:Nat) (S T:Finset A) :=
  D.Cuts (u+1) S T ∧ ∀ x,L.carrier T x ↔
    L.carrier S x ∧ ∀ i,run e x (test P B f (u+1) i)=0
theorem advance (u:Nat) (S:Finset A) : ∃ T,u < k→L.transition P B f u S T:=by
  by_cases h:u < k
  · obtain ⟨T,ht,hv⟩:=L.many (u+1) (Nat.succ_pos _) h (test P B f (u+1))
      (degree_test P B f (u+1)) S univ
    refine ⟨T,fun _ => ⟨ht,fun x => ?_⟩⟩
    simpa only [mem_univ,forall_true_left] using hv x
  · exact ⟨S,fun h' => False.elim (h h')⟩
theorem chain : ∃ S:Nat→Finset A,S 0={L.root} ∧
    ∀ u < k,L.transition P B f u (S u) (S (u+1)):=by
  choose g hg using L.advance P B f
  let S:=fun n => Nat.rec (motive:=fun _ => Finset A) {L.root} g n
  exact ⟨S,rfl,fun u hu => hg u (S u) hu⟩
end Components
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionSequence
end

-- ProjectedCurveAuxiliary.lean
section
section SourceQuadECSectionCover
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
variable {A:Type} {D:Data A} {e:H →+* E} {Q:OuterEnd.Domain E}
namespace Components
variable (L:Components k e D)
variable (P:OuterEnd.Domain H) (B:BasisRows H k) (f:Row→State)
variable (h : ∀ (x:Scalar H) j,value Q (fun i => e (x i)) j=e (value P x j))
variable (S:Nat→Finset A) (h₀:S 0={L.root})
variable (hs : ∀ u < k,L.transition P B f u (S u) (S (u+1)))
include h h₀ hs in
theorem cover [Fintype H] [CharP H 2] [CharP E 2] (x:Tuple H k) (hx:x∈locus (OuterEnd.entry P) B f)
    (u:Nat) (hu:u≤k):L.carrier (S u) (lift e x):=by
  induction u with
  | zero =>
    rw [h₀]
    exact ⟨L.root,mem_singleton_self _,(L.top _).mpr (mapped_tuple e x (mem_filter.mp hx).2.1)⟩
  | succ u ih =>
    rw [(hs u hu).2]
    exact ⟨ih (by omega),rational_zero P B f Q e h x hx (u+1)⟩
include h h₀ hs in
theorem constrained [Fintype E] [CharP E 2] (x:Tuple E k)
    (u:Nat) (hu:u≤k) (hx:L.carrier (S u) x) :
    x∈locus (OuterEnd.entry Q) (mapped e B) (stage f u):=by
  induction u with
  | zero =>
    rw [h₀] at hx
    obtain ⟨c,hc,hx⟩:=hx
    rw [mem_singleton] at hc
    subst c
    refine mem_filter.mpr ⟨mem_univ _,(L.top _).mp hx,?_⟩
    intro j hj
    rw [stage,keep_zero] at hj
    exact False.elim (Nat.lt_irrefl 0 hj)
  | succ u ih =>
    obtain ⟨hc,hz⟩:=((hs u hu).2 x).mp hx
    exact satisfy P B f Q e h x u (ih (by omega) hc) hz
include h in
theorem sections [Fintype H] [Fintype E] [DecidableEq H] [CharP H 2] [CharP E 2]
    {hk:k≤24} (W:Series Q hk) (hk₁:1≤k)
    (hpoint : ∀ j,Q.point j=e (P.point j)) (hm : ∀ c,W.meets (L.U c) (D.dim c)) :
    Nonempty (Sections P B f e W D):=by
  obtain ⟨S,h₀,hs⟩:=L.chain P B f
  refine ⟨⟨hpoint,h,L.U,S,L.root,h₀,L.affine,fun u hu => (hs u hu).1,
    slices L hk₁,?_,?_,fun _ _ c _ => hm c⟩⟩
  · intro x hx
    obtain ⟨c,hc,hx⟩:=L.cover P B f h S h₀ hs x hx k le_rfl
    rw [mem_biUnion]
    exact ⟨c,hc,(rational_mem L c x).mpr hx⟩
  · intro u hu c hc x hx
    exact L.constrained P B f h S h₀ hs x u hu ⟨c,hc,hx⟩
end Components
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionCover
section SourceQuadECBlockRank
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E L:Type} [Field E] [Field L] {k:Nat}
def rootProduct (z:Fin k→L) := ∏ i,(X - C (z i))
theorem rootProduct_degree (z:Fin k→L):(rootProduct z).natDegree=k:=by
  rw [rootProduct,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp
theorem rootProduct_divides (z:Fin k→L) (hz:Function.Injective z) (p:L[X])
    (h : ∀ i,p.eval (z i)=0):rootProduct z∣p:=by
  suffices ∀ S:Finset (Fin k),(∏ i∈S,(X - C (z i)))∣p from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨q,hq⟩:=ih
    have hn:(∏ t∈S,(X - C (z t))).eval (z i)≠0:=by
      rw [eval_prod]
      apply prod_ne_zero_iff.mpr
      intro t ht
      rw [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (fun he => hi (hz he ▸ ht))
    have hh:=h i
    rw [hq,eval_mul] at hh
    obtain ⟨u,hu⟩:=dvd_iff_isRoot.mpr (show IsRoot q (z i) from (mul_eq_zero.mp hh).resolve_left hn)
    refine ⟨u,?_⟩
    rw [hq,hu,prod_insert hi]
    ac_rfl
abbrev Index (k:Nat):=Fin k ⊕ Fin (65536-k)
def family (p:Fin k→ L[X]) (G:L[X]):Index k→ L[X] :=
  Sum.elim p (fun i => G * X^i.val)
def entries (p:Fin k→ L[X]) (G:L[X]) (i:Index k) (t:Fin 65536) :=
  (family p G i).coeff t.val
def onBlock (p:Fin k→ L[X]) (z:Fin k→L) (i j:Fin k):=(p i).eval (z j)
theorem degree_combination {I:Type} [Fintype I] (p:I→ L[X])
    (hp : ∀ i,(p i).natDegree < 65536) (c:I→L) :
    (∑ i,c i • p i).natDegree < 65536:=by
  apply Nat.lt_succ_of_le
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_smul_le _ _).trans (Nat.le_of_lt_succ (hp i))
theorem family_independent (p:Fin k→ L[X]) (G:L[X])
    (hp : ∀ i,(p i).natDegree < 65536) (hd:G.natDegree=k) :
    LinearIndependent L (entries p G)↔LinearIndependent L (family p G):=by
  have hf : ∀ i,(family p G i).natDegree < 65536:=by
    rintro (i|i)
    · exact hp i
    · change (G * X^i.val).natDegree < 65536
      exact lt_of_le_of_lt natDegree_mul_le (by rw [hd,natDegree_X_pow]; omega)
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro hi c h
    apply hi c
    funext i
    simpa only [entries,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,
      coeff_zero] using congrArg (fun q:L[X] => q.coeff i.val) h
  · intro hi c h
    apply hi c
    ext n
    rw [coeff_zero]
    by_cases hn:n < 65536
    · simpa only [entries,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,finsetSum_coeff,
        AddMonoidAlgebra.coeff_smul_apply] using congrFun h ⟨n,hn⟩
    · exact coeff_eq_zero_of_natDegree_lt ((degree_combination _ hf c).trans_le (by omega))
theorem root_factor {u:L} (hu:u≠0) (z:Fin k→L) :
    C u * rootProduct z≠0∧(C u * rootProduct z).natDegree=k:=by
  have hh:rootProduct z≠0:=prod_ne_zero_iff.mpr (fun _ _ => X_sub_C_ne_zero _)
  have he:C u≠0:=C_ne_zero.mpr hu
  exact ⟨mul_ne_zero he hh,by rw [natDegree_mul he hh,natDegree_C,rootProduct_degree,zero_add]⟩
theorem shifted_sum (G:L[X]) (c:Fin (65536-k)→L) :
    ∑ i,c i • (G * X^i.val)=G * ∑ i,C (c i) * X^i.val:=by
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [smul_eq_C_mul,mul_left_comm]
theorem block_independent (hk:k≤24) (p:Fin k→ L[X]) (hp : ∀ i,(p i).natDegree < 65536)
    (z:Fin k→L) (hz:Function.Injective z) {u:L} (hu:u≠0) :
    LinearIndependent L (entries p (C u * rootProduct z)) ↔
      LinearIndependent L (onBlock p z):=by
  let G:=C u * rootProduct z
  have ⟨hne,hd⟩:=root_factor hu z
  rw [family_independent p _ hp hd,Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  constructor
  · intro hi c hc
    let g := ∑ i,c i • p i
    have hv : ∀ i,g.eval (z i)=0:=by
      intro i
      simpa only [g,eval_finsetSum,eval_smul,onBlock,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
        using congrFun hc i
    have hdvd:G∣g:=by
      obtain ⟨q,hq⟩:=rootProduct_divides z hz g hv
      exact ⟨C u⁻¹ * q,by rw [hq]; unfold G; rw [mul_mul_mul_comm,← map_mul,
        mul_inv_cancel₀ hu,map_one,one_mul]⟩
    obtain ⟨q,hq⟩:=hdvd
    have hq':q.natDegree < 65536-k:=by
      by_cases hn:q=0
      · rw [hn,natDegree_zero]; omega
      have hh:g.natDegree < 65536:=degree_combination p hp c
      rw [hq,natDegree_mul hne hn,hd] at hh
      omega
    let a:Index k→L:=Sum.elim c (fun t => (-q).coeff t.val)
    have hsum : ∑ i,a i • family p G i=0:=by
      rw [Fintype.sum_sum_type]
      change g + (∑ i:Fin (65536-k),(-q).coeff i.val • (G * X^i.val))=0
      rw [shifted_sum,Fin.sum_univ_eq_sum_range (fun i => C ((-q).coeff i) * X^i),
        ← as_sum_range_C_mul_X_pow' (-q) (by rwa [natDegree_neg]),mul_neg,← hq,add_neg_cancel]
    intro i
    exact hi a hsum (.inl i)
  · intro hi a ha
    rw [Fintype.sum_sum_type] at ha
    change (∑ i,a (.inl i) • p i) + (∑ i:Fin (65536-k),a (.inr i) • (G * X^i.val))=0 at ha
    rw [shifted_sum] at ha
    have hv (j:Fin k):G.eval (z j)=0:=by
      unfold G
      rw [eval_mul,rootProduct,eval_prod,
        prod_eq_zero (mem_univ j) (by rw [eval_sub,eval_X,eval_C,sub_self]),mul_zero]
    have hl : ∀ i,a (.inl i)=0:=by
      apply hi (fun i => a (.inl i))
      funext j
      have hh:=congrArg (eval (z j)) ha
      simpa only [eval_add,eval_mul,hv,zero_mul,add_zero,eval_zero,eval_finsetSum,eval_smul,
        onBlock,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hh
    simp only [hl,zero_smul,sum_const_zero,zero_add] at ha
    have hh:=(mul_eq_zero.mp ha).resolve_left hne
    rintro (i|i)
    · exact hl i
    · have he:=congrArg (fun q:L[X] => q.coeff i.val) hh
      have eq (x:Fin (65536-k)):i.val=x.val↔i=x:=Fin.ext_iff.symm
      simpa [finsetSum_coeff,coeff_C_mul_X_pow,eq] using he
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECBlockRank
section SourceQuadECSpecialize
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E L:Type} [Field E] [Field L] {k:Nat} {Q:OuterEnd.Domain E}
def lifted (Q:OuterEnd.Domain E) (e:E →+* L) (d:Tuple E k) (i:Fin k) :=
  (Q.poly (d i)).map e
theorem split_perm {I J K:Type} [Fintype I] [Fintype J] [Fintype K]
    (A:I ⊕ J→K→L) :
    perm A = ∑ p∈univ.filter (fun p:(I→K) × (J→K) =>
      Function.Injective (Sum.elim p.1 p.2)),
      (∏ i,A (.inl i) (p.1 i)) * ∏ i,A (.inr i) (p.2 i):=by
  let:DecidableEq (I ⊕ J):=Classical.typeDecidableEq _
  let e:=Equiv.sumArrowEquivProdArrow I J K
  have he (f:I ⊕ J→K):Sum.elim (e f).1 (e f).2=f:=by
    funext i
    cases i <;> rfl
  apply sum_bij (fun f _ => e f)
  · intro f hf
    exact mem_filter.mpr ⟨mem_univ _,by rw [he]; exact (mem_filter.mp hf).2⟩
  · intro f _ g _ h
    exact e.injective h
  · intro p hp
    obtain ⟨f,rfl⟩:=e.surjective p
    refine ⟨f,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    exact (he f) ▸ (mem_filter.mp hp).2
  · intro f _
    rw [Fintype.prod_sum_type]
    rfl
namespace Orbit
variable (O:Orbit Q) (e:E →+* L)
theorem evaluate (d:Tuple E k) (x:L) :
    (eval₂RingHom e x) (O.augmented d) =
      perm (entries (lifted Q e d) ((O.blockPoly k).map (eval₂RingHom e x))):=by
  let φ:=eval₂RingHom e x
  rw [augmented,_root_.map_sum]
  symm
  rw [split_perm]
  unfold selections
  refine sum_congr ?_ ?_
  · ext p
    simp
  intro f _
  rw [minorTerm,_root_.map_mul,_root_.map_prod (eval₂RingHom e x)]
  apply congrArg₂ (· * ·)
  · change _=Polynomial.eval₂ e x (C _)
    rw [eval₂_C,_root_.map_prod]
    exact prod_congr rfl fun i _ => coeff_map e _
  · apply prod_congr rfl
    intro i _
    change ((O.blockPoly k).map φ * X^i.val).coeff (f.2 i).val =
      φ (((O.blockPoly k) * X^i.val).coeff (f.2 i).val)
    rw [← coeff_map,Polynomial.map_mul,Polynomial.map_pow,map_X]
theorem block_test [Fintype L] [CharP L 2] (hk:k≤24) (d:Tuple E k)
    (x:L) (z:Fin k→L) (hz:Function.Injective z) {u:L} (hu:u≠0)
    (hg:(O.blockPoly k).map (eval₂RingHom e x)=C u * rootProduct z) :
    (eval₂RingHom e x) (O.augmented d)≠0↔LinearIndependent L (onBlock (lifted Q e d) z):=by
  have hp (i):(lifted Q e d i).natDegree < 65536 :=
    natDegree_map_le.trans_lt (Q.deg _)
  rw [O.evaluate,hg,← block_independent hk _ hp _ hz hu]
  have hc:Fintype.card (Index k)=Fintype.card (Fin 65536):=by
    unfold Index
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    omega
  exact ⟨perm_independent _,perm_ne_zero _ hc⟩
end Orbit
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSpecialize
section SourceQuadECShift
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {L:Type} [Field L] {k:Nat}
def run (z:Nat→L) (m j:Nat) (i:Fin m):=z (j+i.val)
def tail (p:Fin (k+1)→ L[X]) (i:Fin k):=p i.succ
theorem solve (p:Fin (k+1)→ L[X]) (z:Nat→L) (j:Nat)
    (ht:LinearIndependent L (onBlock (tail p) (run z k j)))
    (hn : ¬LinearIndependent L (onBlock p (run z (k+1) j))) :
    ∃ a:Fin k→L,∀ i:Fin (k+1),(p 0).eval (z (j+i.val)) =
      ∑ t:Fin k,a t • (p t.succ).eval (z (j+i.val)):=by
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨b,hb,r,hr⟩:=hn
  rw [Fin.sum_univ_succ] at hb
  have h (i:Fin (k+1)):b 0 • (p 0).eval (z (j+i.val)) +
      ∑ t:Fin k,b t.succ • (p t.succ).eval (z (j+i.val))=0:=by
    simpa only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,onBlock,run,Pi.zero_apply]
      using congrFun hb i
  have hne:b 0≠0:=by
    intro he
    have hs : ∑ t:Fin k,b t.succ • onBlock (tail p) (run z k j) t=0:=by
      funext i
      simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,onBlock,tail,run,he,zero_smul,
        zero_add,Fin.val_castSucc] using h i.castSucc
    exact hr (Fin.cases he (Fintype.linearIndependent_iff.mp ht (fun t => b t.succ) hs) r)
  refine ⟨fun t => -(b 0)⁻¹ * b t.succ,?_⟩
  intro i
  simp only [mul_smul,← Finset.smul_sum]
  rw [eq_neg_of_add_eq_zero_right (h i),smul_neg,← mul_smul,neg_mul,inv_mul_cancel₀ hne,
    neg_smul,neg_neg,one_smul]
theorem adjacent (p:Fin (k+1)→ L[X]) (z:Nat→L) (j:Nat)
    (ht:LinearIndependent L (onBlock (tail p) (run z k (j+1))))
    (a b:Fin k→L)
    (ha : ∀ i:Fin (k+1),(p 0).eval (z (j+i.val)) =
      ∑ t:Fin k,a t • (p t.succ).eval (z (j+i.val)))
    (hb : ∀ i:Fin (k+1),(p 0).eval (z (j+1+i.val)) =
      ∑ t:Fin k,b t • (p t.succ).eval (z (j+1+i.val))):a=b:=by
  apply _root_.funext
  apply Fintype.linearIndependent_iffₛ.mp ht
  funext i
  have h:=ha i.succ
  rw [show j+i.succ.val=j+1+i.val by simp only [Fin.val_succ]; omega] at h
  simpa only [Finset.sum_apply,Pi.smul_apply,onBlock,tail,run,Fin.val_castSucc]
    using h.symm.trans (hb i.castSucc)
theorem grow (p:Fin (k+1)→ L[X]) (z:Nat→L)
    (hp : ∀ i,(p i).natDegree < 65536) (hi:LinearIndependent L p)
    (hz:Function.Injective (fun i:Fin 65536 => z i.val))
    (ht : ∀ j < 65536,LinearIndependent L (onBlock (tail p) (run z k j))) :
    ∃ j < 65536,LinearIndependent L (onBlock p (run z (k+1) j)):=by
  by_contra! hn
  choose a ha using fun j:Fin 65536 => solve p z j.val (ht _ j.isLt) (hn _ j.isLt)
  have same (n:Nat) (h:n < 65536):a ⟨n,h⟩=a 0:=by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h':n < 65536:=by omega
      exact (adjacent p z n (ht _ h) _ _ (ha ⟨n,h'⟩) (ha ⟨n+1,h⟩)).symm.trans (ih h')
  let q := ∑ t:Fin k,a 0 t • p t.succ
  have hh:p 0=q:=by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hz
    · intro i
      have he:=ha i 0
      rw [Fin.val_zero,add_zero,show a i=a 0 from same i.val i.isLt] at he
      simpa only [q,eval_finsetSum,eval_smul] using he
    · rw [Fintype.card_fin]
      exact max_lt (hp 0) (degree_combination (tail p) (fun i => hp i.succ) (a 0))
  apply hi.notMem_span 0
  rw [hh]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i.succ,Fin.succ_ne_zero _,rfl⟩)
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECShift
section SourceQuadECScalars
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E L:Type} [Field E] [Field L] [Fintype L] {k:Nat}
theorem extension_basis [Algebra E L] :
    ∃ n,∃ v:Fin n→L,LinearIndependent E v ∧
      ∀ x,∃ c:Fin n→E,∑ i,c i • v i=x:=by
  let B := ∃ n,∃ v:Fin n→L,LinearIndependent E v ∧
    ∀ x,∃ c:Fin n→E,∑ i,c i • v i=x
  have grow' (n:Nat) (hn:n≤Fintype.card L) (v:Fin n→L)
      (hv:LinearIndependent E v):B:=by
    induction hn using Nat.decreasingInduction with
    | self =>
      have h:=(Fintype.bijective_iff_injective_and_card v).mpr
        ⟨hv.injective,Fintype.card_fin _⟩
      refine ⟨_,v,hv,fun x => ?_⟩
      exact (Submodule.mem_span_range_iff_exists_fun E).mp (Submodule.subset_span (h.2 x))
    | of_succ n hn ih =>
      by_cases h : ∀ x,x∈Submodule.span E (Set.range v)
      · exact ⟨_,v,hv,fun x => (Submodule.mem_span_range_iff_exists_fun E).mp (h x)⟩
      push Not at h
      obtain ⟨x,hx⟩:=h
      exact ih _ (extend v hv x hx)
  exact grow' 0 (Nat.zero_le _) Fin.elim0 linearIndependent_empty_type
theorem extension_independent (Q:OuterEnd.Domain E) (e:E →+* L)
    (d:Tuple E k) (h:LinearIndependent E d) :
    LinearIndependent L (lifted Q e d):=by
  let:Algebra E L:=e.toAlgebra
  obtain ⟨n,v,hv,hs⟩:=extension_basis (E:=E) (L:=L)
  rw [Fintype.linearIndependent_iff]
  intro a ha
  choose c hc using fun i => hs (a i)
  have eqn (m:Nat) : ∀ t,∑ i,c i t * (Q.poly (d i)).coeff m=0:=by
    apply Fintype.linearIndependent_iff.mp hv
    have he : ∑ i,a i * e ((Q.poly (d i)).coeff m)=0:=by
      simpa only [lifted,Polynomial.finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,
        smul_eq_mul,Polynomial.coeff_map,Polynomial.coeff_zero] using
        congrArg (fun p:Polynomial L => p.coeff m) ha
    simp only [Finset.sum_smul]
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) he
    rw [← hc i,sum_mul]
    apply sum_congr rfl
    intro t _
    change e (c i t * (Q.poly (d i)).coeff m) * v t =
      e (c i t) * v t * e ((Q.poly (d i)).coeff m)
    rw [map_mul,mul_right_comm]
  have cz (t:Fin n) : ∀ i,c i t=0:=by
    apply Fintype.linearIndependent_iff.mp h (fun i => c i t)
    apply Q.inj
    rw [map_sum,map_zero]
    ext m
    simp only [map_smul,Polynomial.finsetSum_coeff,AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul,Polynomial.coeff_zero]
    exact eqn m t
  intro i
  rw [← hc i]
  exact sum_eq_zero fun t _ => by rw [cz t,zero_smul]
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECScalars
section SourceQuadECNonzero
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.Orbit
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {E L:Type} [Field E] [Field L] {k:Nat} {Q:OuterEnd.Domain E}
abbrev Trial:=Fin 2500000
structure Auxiliary (O:Orbit Q) (e:E →+* L) where
  z:Trial→Nat→L
  mid:Nat→Trial→Nat→L
  distinct : ∀ i,∀ a < 65574,∀ b < 65574,z i a=z i b→a=b
  disjoint : ∀ k,0 < k→k≤24 → ∀ i j,∀ a < 65536,∀ b < 65536,
    mid k i a=mid k j b→i=j
  factors : ∀ k,0 < k→k≤24 → ∀ i,∀ j < 65536,∃ u≠0,
    (O.blockPoly k).map (eval₂RingHom e (mid k i j))=C u * rootProduct (run (z i) k j)
variable {O:Orbit Q} {e:E →+* L} (A:Auxiliary O e)
theorem Auxiliary.avoids (A:Auxiliary O e) (hk:k≤24) (hk':0 < k)
    (d:Tuple E k) (hne:O.augmented d≠0) :
    ∃ i,∀ j < 65536,eval₂RingHom e (A.mid k i j) (O.augmented d)≠0:=by
  by_contra! hh
  choose j hj hz using hh
  have hi:Function.Injective (fun i => A.mid k i (j i)) :=
    fun i t h => A.disjoint k hk' hk i t _ (hj i) _ (hj t) h
  apply (Polynomial.map_ne_zero_iff e.injective).mpr hne
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
  · intro i
    rw [eval_map]
    exact hz i
  · apply natDegree_map_le.trans_lt
    apply (O.degree_bound d).trans_lt
    rw [Fintype.card_fin]
    unfold budget
    exact lt_of_le_of_lt (Nat.mul_le_mul hk (Nat.sub_le 65536 k)) (by decide)
variable [Fintype L] [CharP L 2]
theorem Auxiliary.good (A:Auxiliary O e) (hk:k≤24) (hk':0 < k)
    (d:Tuple E k) (i:Trial) (j:Nat) (hj:j < 65536) :
    eval₂RingHom e (A.mid k i j) (O.augmented d)≠0 ↔
      LinearIndependent L (onBlock (lifted Q e d) (run (A.z i) k j)):=by
  obtain ⟨u,hu,he⟩:=A.factors k hk' hk i j hj
  refine O.block_test e hk d _ _ ?_ hu he
  intro a b h
  have:j + a.val=j + b.val:=A.distinct i _ (by omega) _ (by omega) h
  exact Fin.ext (by omega)
theorem augmented_ne_zero (A:Auxiliary O e) {k:Nat} (hk:k≤24) (hk':0 < k)
    (d:Tuple E k) (hd:LinearIndependent E d):O.augmented d≠0:=by
  induction k with
  | zero => omega
  | succ m ih =>
    let p:=lifted Q e d
    have hrun : ∃ i,∀ j < 65536,LinearIndependent L (onBlock (tail p) (run (A.z i) m j)):=by
      by_cases hm:m=0
      · subst m
        exact ⟨0,fun _ _ => linearIndependent_empty_type⟩
      let d':Tuple E m:=fun i => d i.succ
      have hli:LinearIndependent E d':=hd.comp Fin.succ (Fin.succ_injective _)
      obtain ⟨i,hi⟩:=A.avoids (by omega:m≤24) (by omega) d' (ih (by omega) (by omega) d' hli)
      exact ⟨i,fun j hj => (A.good (by omega) (by omega) d' i j hj).mp (hi j hj)⟩
    obtain ⟨i,hi⟩:=hrun
    have hz:Function.Injective (fun j:Fin 65536 => A.z i j.val) :=
      fun a b h => Fin.ext (A.distinct i a.val (by omega) b.val (by omega) h)
    have hp (t):(p t).natDegree < 65536:=natDegree_map_le.trans_lt (Q.deg _)
    obtain ⟨j,hj,hl⟩:=grow p (A.z i) hp (extension_independent Q e d hd) hz hi
    exact fun h => ((A.good hk hk' d i j hj).mpr hl) (by rw [h,map_zero])
theorem zero_of_auxiliary (A:Auxiliary O e) {hk:k≤24} (hk':0 < k)
    (W:Series Q hk) (hr:O.represents W):W.zeroBound :=
  O.zero_bound W hr (augmented_ne_zero A hk hk')
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.Orbit
end SourceQuadECNonzero
section SourceQuadECAuxiliary
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {G:Type} [AddCommGroup G]
abbrev Seg:=Fin 140000
def pos (T A:G) (j:Nat):=A + j • T
def apart (T A B:G) :=
  ∀ i < 140000,∀ j < 140000,
    pos T A i≠pos T B j∧pos T A i ≠ - pos T B j
theorem apart_symm {T A B:G} (h:apart T A B):apart T B A:=by
  intro i hi j hj
  have he:=h j hj i hi
  exact ⟨Ne.symm he.1,fun he' => he.2 (by rw [he',neg_neg])⟩
def regular (T A:G) :=
  apart T A 0 ∧ ∀ i < 140000,∀ j < 140000,pos T A i ≠ - pos T A j
def conflict (T B:G):Finset G :=
  univ.biUnion fun ij:Seg × Seg =>
    {pos T B ij.2.val - ij.1.val • T,-pos T B ij.2.val - ij.1.val • T}
-- The bound holds at every segment length. Specialize only after counting the pairs.
omit [AddCommGroup G] in
private theorem segment_bound (n : ℕ) (f : Fin n × Fin n → Finset G)
    (h : ∀ i, (f i).card ≤ 2) :
    (univ.biUnion f).card ≤ n * n * 2 := by
  refine (card_biUnion_le_card_mul univ _ 2 (fun i _ => h i)).trans ?_
  rw [card_univ,Fintype.card_prod,Fintype.card_fin]
theorem conflict_bound (T B:G):(conflict T B).card≤140000 * 140000 * 2:=
  segment_bound 140000 (fun ij =>
    {pos T B ij.2.val - ij.1.val • T, -pos T B ij.2.val - ij.1.val • T})
    (fun _ => card_le_two)
theorem avoids_conflict {T A B:G} (h:A∉conflict T B):apart T A B:=by
  intro i hi j hj
  simp only [conflict,mem_biUnion,mem_univ,true_and,not_exists] at h
  have hr:A∉({pos T B j - i • T,-pos T B j - i • T}:Finset G) :=
    h (⟨i,hi⟩,⟨j,hj⟩)
  simpa only [mem_insert,mem_singleton,eq_sub_iff_add_eq,not_or,pos] using hr
variable [Fintype G]
def doubleFiber (X:G):=univ.filter fun a => a + a=X
def tangencies (T:G) :=
  univ.biUnion fun ij:Seg × Seg => doubleFiber (-(ij.1.val • T + ij.2.val • T))
theorem tangencies_bound (T:G) (hf : ∀ x:G,(doubleFiber x).card≤2) :
    (tangencies T).card≤140000 * 140000 * 2:=
  segment_bound 140000 (fun ij => doubleFiber (-(ij.1.val • T + ij.2.val • T)))
    (fun _ => hf _)
theorem avoids_tangent {T A:G} (h:A∉tangencies T) :
    ∀ i < 140000,∀ j < 140000,pos T A i ≠ -pos T A j:=by
  intro i hi j hj he
  simp only [tangencies,mem_biUnion,doubleFiber,mem_filter_univ,mem_univ,true_and,not_exists] at h
  apply h (⟨i,hi⟩,⟨j,hj⟩)
  apply eq_neg_of_add_eq_zero_left
  change A + A + (i • T + j • T)=0
  rw [add_add_add_comm]
  exact add_eq_zero_iff_eq_neg.mpr he
theorem choose_runs (T:G) (hG:2^57≤Fintype.card G)
    (hf : ∀ x:G,(doubleFiber x).card≤2) :
    ∃ A:Orbit.Trial→G,(∀ i,regular T (A i)) ∧ ∀ i j,i≠j→apart T (A i) (A j):=by
  suffices ∀ n≤2500000,∃ A:Fin n→G,(∀ i,regular T (A i)) ∧
      ∀ i j,i≠j→apart T (A i) (A j) from this _ le_rfl
  intro n hn
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨A,hr,ha⟩:=ih (by omega)
    let banned:=univ.biUnion fun i:Fin n => conflict T (A i)
    have hb:banned.card≤n * (140000 * 140000 * 2):=by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ _ (fun _ _ => conflict_bound T _)).trans
      rw [card_univ,Fintype.card_fin,smul_eq_mul]
    have hu:(banned∪conflict T 0∪tangencies T).card < (univ:Finset G).card:=by
      rw [card_univ]
      have h₁:=card_union_le banned (conflict T 0)
      have h₂:=card_union_le (banned∪conflict T 0) (tangencies T)
      have h₃:=tangencies_bound T hf
      have h₄:=conflict_bound T 0
      omega
    obtain ⟨x,_,hx⟩:=exists_mem_notMem_of_card_lt_card hu
    simp only [mem_union,not_or] at hx
    have hbanned:=hx.1.1
    simp only [banned,mem_biUnion,mem_univ,true_and,not_exists] at hbanned
    have he (i):apart T x (A i):=avoids_conflict (hbanned i)
    refine ⟨Fin.cons x A,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun t => ?_) i
      · exact ⟨avoids_conflict hx.1.2,avoids_tangent hx.2⟩
      · simpa only [Fin.cons_succ] using hr t
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · exact fun hn => False.elim (hn rfl)
      · rename_i j; intro _; simpa using he j
      · rename_i i; simpa using apart_symm (he i)
      · rename_i i j; simpa using ha i j
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECAuxiliary
end

-- ProjectedCurveSectionSpan.lean
section
section SourceQuadECGroup
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {G E L:Type} [AddCommGroup G] [Field E] [Field L] {β:L}
structure Curve (G:Type) [AddCommGroup G] (β:L) where
  x:G→L
  y:G→L
  curve : ∀ a,a≠0→ onCurve β (x a) (y a)
  inj : ∀ a b,a≠0→b≠0→x a=x b→y a=y b→a=b
  neg : ∀ a,a≠0→x (-a)=x a∧y (-a)=y a + x a
  add : ∀ a b,a≠0→b≠0→x a≠x b →
    x (a+b)=chord (x a) (y a) (x b) (y b)
namespace Curve
variable (D:Curve G β)
theorem torsion (a:G) (ha:a≠0) (he:a+a=0):D.x a=0:=by
  have h:=(D.neg a ha).2
  rw [← eq_neg_of_add_eq_zero_left he] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
variable [CharP L 2]
theorem equal (a b:G) (ha:a≠0) (hb:b≠0) (he:D.x a=D.x b) :
    a=b∨a = -b:=by
  have h:=D.curve a ha
  have g:=D.curve b hb
  unfold onCurve at h g
  rw [he] at h
  have hh:(D.y a-D.y b) * (D.y a + D.y b + D.x b)=0:=by
    rw [show (D.y a-D.y b) * (D.y a + D.y b + D.x b) =
      (D.y a^2+D.x b*D.y a) - (D.y b^2+D.x b*D.y b) by ring,h,g,sub_self]
  rcases mul_eq_zero.mp hh with h'|h'
  · exact Or.inl (D.inj a b ha hb he (sub_eq_zero.mp h'))
  · refine Or.inr (D.inj a (-b) ha (neg_ne_zero.mpr hb)
      (he.trans (D.neg b hb).1.symm) ?_)
    rw [add_assoc] at h'
    rw [(D.neg b hb).2]
    exact add_right_cancel (h'.trans (twice _).symm)
include D in
theorem double_bound [Fintype G] (x:G):(doubleFiber x).card≤2:=by
  have h₀:(doubleFiber (0:G)).card≤2:=by
    have hz:(0:G)∈doubleFiber 0:=by simp [doubleFiber]
    rw [← card_erase_add_one hz]
    apply Nat.add_le_add_right _ 1
    apply card_le_one.mpr
    intro a ha b hb
    simp only [mem_erase,doubleFiber,mem_filter_univ] at ha hb
    exact (D.equal a b ha.1 hb.1
      ((D.torsion a ha.1 ha.2).trans (D.torsion b hb.1 hb.2).symm)).elim id
        (fun he => he.trans (eq_neg_of_add_eq_zero_left hb.2).symm)
  by_cases hx:(doubleFiber x).Nonempty
  · obtain ⟨a,ha⟩:=hx
    apply le_trans _ h₀
    refine card_le_card_of_injOn (fun b => b-a) ?_ (fun _ _ _ _ he => sub_left_inj.mp he)
    intro b hb
    simp only [mem_coe,doubleFiber,mem_filter_univ] at ha hb ⊢
    rw [← add_sub_add_comm,hb,ha,sub_self]
  · rw [not_nonempty_iff_eq_empty.mp hx]
    simp
end Curve
theorem pos_ne_zero {T A:G} (hr:regular T A) (i:Nat) (hi:i < 140000) :
    pos T A i≠0:=by
  simpa [pos] using (hr.1 i hi 0 (by decide)).1
theorem multiples_ne_zero {T:G}
    (hp : ∀ i < 140000,∀ j < 140000,i • T=j • T→i=j)
    (n:Nat) (hn:n < 140000) (hn':0 < n):n • T≠0:=by
  intro he
  exact hn'.ne' (hp n hn 0 (by decide) (by rw [he,zero_smul]))
theorem lift_quad (e:E →+* L) (b t:E) (x:L) :
    (quad b t).map (eval₂RingHom e x)=(quad (e b) (e t)).map (evalRingHom x):=by
  simp only [quad,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,map_X,map_C,coe_evalRingHom,eval_pow,eval_mul,eval_add,eval_C,eval_X,
    coe_eval₂RingHom,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X]
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECGroup
section SourceQuadECTranslate
namespace Lvm6.ProjectedCode.Width25.Geometry.EC.Orbit
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {G E L:Type} [AddCommGroup G] [Field E] [Field L]
variable {Q:OuterEnd.Domain E} {O:Orbit Q} {e:E →+* L}
structure Lift (O:Orbit Q) (e:E →+* L) (G:Type) [AddCommGroup G] where
  D:Curve G (e O.β)
  T:G
  separated : ∀ i < 140000,∀ j < 140000,i • T=j • T→i=j
  agrees : ∀ n < 24,0 < n→D.x (n • T)=e (O.x (512*n % 4294967296))
namespace Lift
variable (U:Lift O e G) {A:G} {k:Nat}
def abscissa (A:G) (a:Nat):=U.D.x (pos U.T A (2*a))
def middle (k:Nat) (A:G) (a:Nat):=U.D.x (pos U.T A (2*a+k-1))
variable [CharP L 2]
theorem abscissa_inj (h:regular U.T A) (i:Nat) (hi:i < 65574)
    (j:Nat) (hj:j < 65574) (he:U.abscissa A i=U.abscissa A j):i=j:=by
  have h₁:2*i < 140000:=by omega
  have h₂:2*j < 140000:=by omega
  rcases U.D.equal _ _ (pos_ne_zero h _ h₁) (pos_ne_zero h _ h₂) he with h'|h'
  · have:=U.separated _ h₁ _ h₂ (add_left_cancel h')
    omega
  · exact False.elim (h.2 _ h₁ _ h₂ h')
theorem different {B:G} (h:regular U.T A) (g:regular U.T B)
    (hd:apart U.T A B) (hk:k≤24) (i:Nat) (hi:i < 65536)
    (j:Nat) (hj:j < 65536):U.middle k A i≠U.middle k B j:=by
  have h₁:2*i+k-1 < 140000:=by omega
  have h₂:2*j+k-1 < 140000:=by omega
  intro he
  exact (U.D.equal _ _ (pos_ne_zero h _ h₁) (pos_ne_zero g _ h₂) he).elim
    (hd _ h₁ _ h₂).1 (hd _ h₁ _ h₂).2
theorem pair_regular (h:regular U.T A) (hk:k≤24)
    (j:Nat) (hj:j < 65536) (i:Fin (k/2)) :
    U.middle k A j≠U.D.x ((k-1-2*i.val) • U.T):=by
  have h₁:2*j+k-1 < 140000:=by omega
  have h₂:k-1-2*i.val < 140000:=Nat.lt_trans (shift_bounds hk i).1 (by decide)
  have ha:=h.1 _ h₁ _ h₂
  rw [show pos U.T 0 (k-1-2*i.val)=(k-1-2*i.val) • U.T by rw [pos,zero_add]] at ha
  intro he
  exact (U.D.equal _ _ (pos_ne_zero h _ h₁)
    (multiples_ne_zero U.separated _ h₂ (shift_bounds hk i).2) he).elim ha.1 ha.2
theorem paired (h:regular U.T A) (hk:k≤24)
    (j:Nat) (hj:j < 65536) (i:Fin (k/2)) :
    (quad O.β (O.shift k i)).map (eval₂RingHom e (U.middle k A j)) =
      C ((U.middle k A j + e (O.shift k i))^2) *
        ((X - C (U.abscissa A (j+(k-1-i.val)))) * (X - C (U.abscissa A (j+i.val)))):=by
  let B:=pos U.T A (2*j+k-1)
  let C':=(k-1-2*i.val) • U.T
  have bounds:=shift_bounds hk i
  have hn:B≠0:=pos_ne_zero h _ (by omega)
  have ht:C'≠0:=multiples_ne_zero U.separated _ (Nat.lt_trans bounds.1 (by decide)) bounds.2
  have hx:U.D.x B≠U.D.x C':=U.pair_regular h hk j hj i
  have hs:U.D.x B + U.D.x C'≠0 :=
    fun he => hx (add_right_cancel (he.trans (twice _).symm))
  have hh:=chord_pair (U.D.curve _ hn) (U.D.curve _ ht) hs
  have hneg:=U.D.neg _ ht
  have hright:B + C'=pos U.T A (2*(j+(k-1-i.val))):=by
    dsimp [B,C',pos]
    rw [add_assoc,← add_nsmul,(shift_positions i j).2]
  have hleft:B + -C'=pos U.T A (2*(j+i.val)):=by
    dsimp [B,C',pos]
    rw [← (shift_positions i j).1,add_nsmul,add_assoc,add_assoc,add_neg_cancel,add_zero]
  have he:e (O.shift k i)=U.D.x C' :=
    (U.agrees (k-1-2*i.val) bounds.1 bounds.2).symm
  have hl:=U.D.add _ _ hn (neg_ne_zero.mpr ht) (by rwa [hneg.1])
  rw [hneg.1,hneg.2] at hl
  rw [lift_quad,he,abscissa,abscissa,← hright,← hleft,U.D.add _ _ hn ht hx,hl]
  exact factor_quad hh.1 hh.2
theorem factors (h:regular U.T A) (hk:k≤24)
    (j:Nat) (hj:j < 65536) : ∃ u≠0,
    (O.blockPoly k).map (eval₂RingHom e (U.middle k A j)) =
      C u * rootProduct (run (U.abscissa A) k j):=by
  let f (i:Nat):L[X]:=X - C (U.abscissa A (j+i))
  have hm:(if k%2=1 then X-C X else 1:E[X][X]).map (eval₂RingHom e (U.middle k A j)) =
      (if k%2=1 then f (k/2) else 1):=by
    split
    · rename_i ho
      simp only [Polynomial.map_sub,map_X,map_C,coe_eval₂RingHom,eval₂_X,f,middle,abscissa,
        show 2*j+k-1=2*(j+k/2) by omega]
    · simp
  have he (i:Fin (k/2)) :
      (quad O.β (O.shift k i)).map (eval₂RingHom e (U.middle k A j)) =
        C ((U.middle k A j + e (O.shift k i))^2) * (f (k-1-i.val) * f i.val) :=
    U.paired h hk j hj i
  refine ⟨∏ i:Fin (k/2),(U.middle k A j + e (O.shift k i))^2,?_,?_⟩
  · refine prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ ?_)
    intro hz
    have hh:e (O.shift k i)=U.D.x ((k-1-2*i.val) • U.T) :=
      (U.agrees (k-1-2*i.val) (by omega) (by omega)).symm
    rw [hh] at hz
    exact U.pair_regular h hk j hj i (add_right_cancel (hz.trans (twice _).symm))
  · have hprod:rootProduct (run (U.abscissa A) k j) = ∏ i∈range k,f i :=
      Fin.prod_univ_eq_prod_range f k
    rw [blockPoly,Polynomial.map_mul,hm,Polynomial.map_prod,hprod,paired_product f]
    simp only [he,prod_mul_distrib,_root_.map_prod]
    ac_rfl
include U in
theorem auxiliary [Fintype G] (hG:2^57≤Fintype.card G):Nonempty (Auxiliary O e):=by
  obtain ⟨A,hr,ha⟩:=choose_runs U.T hG U.D.double_bound
  exact ⟨{
    z:=fun i => U.abscissa (A i)
    mid:=fun k i => U.middle k (A i)
    distinct:=fun i => U.abscissa_inj (hr i)
    disjoint:=fun _ _ hk i j a h₁ b h₂ he => by
      by_contra hn
      exact U.different (hr i) (hr j) (ha i j hn) hk a h₁ b h₂ he
    factors:=fun _ _ hk i => U.factors (hr i) hk
  }⟩
include U in
theorem zero_bound [Fintype G] [Fintype L] (hG:2^57≤Fintype.card G)
    {hk:k≤24} (hk':0 < k) (W:Series Q hk) (hr:O.represents W):W.zeroBound:=by
  obtain ⟨A⟩:=U.auxiliary hG
  exact zero_of_auxiliary A hk' W hr
end Lift
end
end Lvm6.ProjectedCode.Width25.Geometry.EC.Orbit
end SourceQuadECTranslate
section SourceQuadECExterior
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {I J K S R L:Type} [Fintype I] [Fintype J] [Fintype K] [Fintype S]
variable [CommRing R] [CommRing L]
def injections (I J:Type) [Fintype I] [Fintype J] :=
  univ.filter (Function.Injective (α:=I) (β:=J))
theorem inj_mem (f:I→J):f∈injections I J↔Function.Injective f:=by
  simp [injections]
def det (A:I→J→R):R := ∑ f∈injections I J,∏ i,A i (f i)
def bordered (P:I→J→R) (W:S→J→R):=det (Sum.elim P W)
theorem det_map (A:I→J→R) (φ:R →+* L) :
    φ (det A)=det (fun i j => φ (A i j)):=by
  simp only [det,map_sum,map_prod]
theorem det_reindex (A:I→J→R) (e:I ≃ I) :
    det (A ∘ e)=det A:=by
  symm
  apply sum_bij (fun f _ => f ∘ e)
  · exact fun f hf => (inj_mem _).mpr (((inj_mem _).mp hf).comp e.injective)
  · intro f _ g _ h
    exact funext fun i => by simpa using congrFun h (e.symm i)
  · intro g hg
    exact ⟨g ∘ e.symm,(inj_mem _).mpr (((inj_mem _).mp hg).comp e.symm.injective),
      funext fun i => congrArg g (e.symm_apply_apply i)⟩
  · intro f _
    exact (Equiv.prod_comp e (fun i => A i (f i))).symm
theorem det_transpose (A:I→J→R) (hc:Fintype.card I=Fintype.card J) :
    det (fun j i => A i j)=det A:=by
  have bij (f:J→I) (hf:f∈injections J I) :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨(inj_mem f).mp hf,hc.symm⟩
  let e (f:J→I) (hf:f∈injections J I):=Equiv.ofBijective f (bij f hf)
  apply sum_bij (fun f hf => ((e f hf).symm:I→J))
  · exact fun f hf => (inj_mem _).mpr (e f hf).symm.injective
  · intro f hf g hg he
    have h:(e f hf).symm=(e g hg).symm:=Equiv.ext fun t => congrFun he t
    exact congrArg (fun u:J ≃ I => (u:J→I)) (by simpa using congrArg Equiv.symm h)
  · intro g hg
    let u:=Equiv.ofBijective g
      ((Fintype.bijective_iff_injective_and_card g).mpr ⟨(inj_mem g).mp hg,hc⟩)
    have h:(u.symm:J→I)∈injections J I:=(inj_mem _).mpr u.symm.injective
    refine ⟨u.symm,h,?_⟩
    have he:e u.symm h=u.symm:=Equiv.ext fun _ => rfl
    rw [he,Equiv.symm_symm]
    rfl
  · intro f hf
    have h:=Equiv.prod_comp (e f hf).symm (fun j => A (f j) j)
    have ht (i):f ((e f hf).symm i)=i:=(e f hf).apply_symm_apply i
    simpa only [ht] using h.symm
theorem bordered_reindex (P:I→J→R) (W:S→J→R) (e:I ≃ I) :
    bordered (P ∘ e) W=bordered P W:=by
  have h:Sum.elim (P ∘ e) W=Sum.elim P W ∘ Equiv.sumCongr e (Equiv.refl S):=by
    funext i; cases i <;> rfl
  rw [bordered,h,det_reindex]
  rfl
variable [CharP R 2]
theorem det_repeated (A:I→J→R) {a b:I} (hab:a≠b) (he:A a=A b) :
    det A=0:=by
  let e:=Equiv.swap a b
  have hs (i:I):A (e i)=A i:=by
    by_cases ha:i=a
    · subst i; simpa [e] using he.symm
    by_cases hb:i=b
    · subst i; simpa [e] using he
    rw [show e i=i from Equiv.swap_apply_of_ne_of_ne ha hb]
  have hz:(2:R)=0:=by exact_mod_cast CharP.cast_eq_zero R 2
  apply sum_involution (fun f _ => f ∘ e)
  · intro f _
    have ht:=Equiv.prod_comp e (fun i => A i (f i))
    simp only [hs] at ht
    simp only [Function.comp_apply,ht,← two_mul,hz,zero_mul]
  · intro f hf _ h
    have hx:=(inj_mem _).mp hf (congrFun h a)
    exact hab (by simpa [e] using hx.symm)
  · exact fun f hf => (inj_mem _).mpr (((inj_mem _).mp hf).comp e.injective)
  · intro f _
    funext i
    simp [e]
theorem bordered_expand (B:K→J→R) (W:S→J→R) (a:I→K→R) :
    bordered (fun i j => ∑ t,a i t * B t j) W =
      ∑ f∈injections I K,(∏ i,a i (f i)) * bordered (B ∘ f) W:=by
  have h : ∑ f∈injections I K,(∏ i,a i (f i)) * bordered (B ∘ f) W =
      ∑ f:I→K,(∏ i,a i (f i)) * bordered (B ∘ f) W:=by
    refine sum_subset (subset_univ _) ?_
    intro f _ hn
    rw [inj_mem] at hn
    unfold Function.Injective at hn
    push Not at hn
    obtain ⟨i,t,he,hi⟩:=hn
    rw [bordered,det_repeated _ (show (Sum.inl i:I ⊕ S)≠Sum.inl t from
      fun hh => hi (Sum.inl.inj hh)) (congrArg B he),mul_zero]
  rw [h]
  simp only [bordered,det,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.prod_sum (κ:=fun _:I => K),sum_mul,mul_sum,prod_mul_distrib,
    Function.comp_apply,mul_assoc]
  rw [sum_comm]
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECExterior
section SourceQuadECCramer
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {I J S R:Type} [Fintype I] [Fintype J] [Fintype S]
variable [CommRing R]
omit [Fintype J] in
theorem update_prod [DecidableEq I] (A:I→J→R) (i:I) (v:J→R) (f:I→J) :
    ∏ l,Function.update A i v l (f l) =
      v (f i) * ∏ l∈univ.erase i,A l (f l):=by
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  exact congrArg (_ * ·) (prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (mem_erase.mp hl).1])
variable [CharP R 2]
theorem cramer [DecidableEq I] (A:I→J→R) (v:J→R)
    (hc:Fintype.card I=Fintype.card J) (t:J) :
    ∑ i,det (Function.update A i v) * A i t=det A * v t:=by
  let T:J→J→I→R:=fun j => Function.update (fun l i => A i l) j (fun i => A i t)
  have he : ∑ i,det (Function.update A i v) * A i t =
      ∑ j,v j * det (fun i l => T j l i):=by
    simp only [det,sum_mul,mul_sum]
    rw [sum_comm,sum_comm (s:=(univ:Finset J))]
    apply sum_congr rfl
    intro f hf
    have hi:=(inj_mem _).mp hf
    let e:=Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩)
    rw [← Equiv.sum_comp e (fun j => v j * ∏ i,T j (f i) i)]
    apply sum_congr rfl
    intro i _
    have h : ∏ l,T (f i) (f l) l=A i t * ∏ l∈univ.erase i,A l (f l):=by
      rw [← mul_prod_erase _ _ (mem_univ i)]
      dsimp [T]
      rw [Function.update_self]
      apply congrArg (_ * ·)
      exact prod_congr rfl fun l hl => by
        rw [Function.update_of_ne (fun he => (mem_erase.mp hl).1 (hi he))]
    change _=v (f i) * ∏ l,T (f i) (f l) l
    rw [h,update_prod]
    ac_rfl
  rw [he,sum_eq_single_of_mem t (mem_univ t)]
  · simp [T,mul_comm]
  · intro j _ hj
    rw [det_transpose _ hc.symm,det_repeated _ hj,mul_zero]
    dsimp [T]
    rw [Function.update_self,Function.update_of_ne hj.symm]
theorem bordered_mix (P:I→J→R) (W:S→J→R) (a:I→(I ⊕ S)→R) :
    bordered (fun i j => ∑ t,a i t * Sum.elim P W t j) W =
      det (fun i l => a i (.inl l)) * bordered P W:=by
  let good (f:I→I ⊕ S) := ∀ i s,f i≠Sum.inr s
  let h (f:I→I ⊕ S):=(∏ i,a i (f i)) * bordered (Sum.elim P W ∘ f) W
  have hz : ∑ f∈injections I (I ⊕ S) with good f,h f = ∑ f∈injections I (I ⊕ S),h f:=by
    apply sum_subset (filter_subset _ _)
    intro f hf hg
    have hn : ¬ good f:=fun he => hg (mem_filter.mpr ⟨hf,he⟩)
    unfold good at hn
    push Not at hn
    obtain ⟨i,s,he⟩:=hn
    dsimp [h,bordered]
    rw [det_repeated _ (show (Sum.inl i:I ⊕ S)≠Sum.inr s by simp),mul_zero]
    simp [he]
  rw [bordered_expand,← hz,det,sum_mul]
  symm
  apply sum_bij (fun g _ i => Sum.inl (g i))
  · intro g hg
    exact mem_filter.mpr ⟨(inj_mem _).mpr (Sum.inl_injective.comp ((inj_mem _).mp hg)),
      fun _ _ => by simp⟩
  · intro f _ g _ he
    exact funext fun i => Sum.inl.inj (congrFun he i)
  · intro f hf
    have hx (i) : ∃ t,f i=Sum.inl t:=by
      cases he:f i with
      | inl t => exact ⟨t,rfl⟩
      | inr t => exact False.elim ((mem_filter.mp hf).2 i t he)
    choose g hg using hx
    refine ⟨g,(inj_mem _).mpr ?_,funext fun i => (hg i).symm⟩
    intro i l he
    apply (inj_mem _).mp (mem_filter.mp hf).1
    rw [hg i,hg l,he]
  · intro f hf
    let e:=Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨(inj_mem f).mp hf,rfl⟩)
    exact congrArg (_ * ·) (bordered_reindex P W e).symm
omit [CharP R 2] in
theorem bordered_scaled (P:I→J→R) (W:S→J→R) (c:R) :
    bordered (fun i j => c * P i j) W=c ^ Fintype.card I * bordered P W:=by
  simp only [bordered,det,Fintype.prod_sum_type,Sum.elim_inl,Sum.elim_inr,
    prod_mul_distrib,prod_const,card_univ,mul_assoc,mul_sum]
def replace (P V:I→J→R) (W:S→J→R) (i l:I) :=
  det (Function.update (Sum.elim V W) (Sum.inl l) (P i))
theorem replace_det [IsDomain R] (P V:I→J→R) (W:S→J→R)
    (hc:Fintype.card (I ⊕ S)=Fintype.card J) (hp:0 < Fintype.card I)
    (hn:bordered V W≠0) :
    det (replace P V W)=bordered P W * bordered V W ^ (Fintype.card I - 1):=by
  let a:=fun i t => det (Function.update (Sum.elim V W) t (P i))
  have h:=bordered_mix V W a
  have he (i:I) (j:J) : ∑ t,a i t * Sum.elim V W t j=bordered V W * P i j :=
    cramer (Sum.elim V W) (P i) hc j
  simp only [he,bordered_scaled] at h
  apply mul_right_cancel₀ hn
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hp,mul_comm (bordered P W)]
  exact h.symm
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECCramer
section SourceQuadECJets
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
variable {I E:Type} [Field E] {k:Nat}
theorem low_product {m:Nat} (s:Finset I) (p q:I→E[X])
    (he : ∀ i,∀ n≤m,(p i).coeff n=(q i).coeff n) :
    ∀ n≤m,(∏ i∈s,p i).coeff n=(∏ i∈s,q i).coeff n:=by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    intro n hn
    rw [prod_insert hi,prod_insert hi,coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro t ht
    have:=mem_antidiagonal.mp ht
    rw [he i _ (by omega),ih _ (by omega)]
theorem product_coeff (p:Fin k→E[X]) (m:Nat) :
    (∏ i,p i).coeff m = ∑ a∈terms k m,∏ i,(p i).coeff (a i).val:=by
  let c:=fun (i:Fin k) (n:Fin (m+1)) => C ((p i).coeff n.val) * X^n.val
  let q:=fun i => ∑ n,c i n
  have he (i:Fin k) (n:Nat) (hn:n≤m):(p i).coeff n=(q i).coeff n:=by
    let t:Fin (m+1):=⟨n,by omega⟩
    have eq (x:Fin (m+1)):n=x.val↔t=x:=(Fin.ext_iff (a:=t) (b:=x)).symm
    simp [q,c,eq,t]
  rw [low_product univ p q he m le_rfl]
  dsimp [q]
  rw [Fintype.prod_sum c,finsetSum_coeff,terms,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  dsimp [c]
  rw [prod_mul_distrib,← _root_.map_prod,prod_pow_eq_pow_sum,coeff_C_mul_X_pow]
  simp only [eq_comm]
variable [CharP E 2]
def alternating (E:Type) [Field E] [CharP E 2] (k:Nat):Alternating E k where
  form:=det
  linear:=fun A i => ∑ f∈injections (Fin k) (Fin k),
    (∏ l∈univ.erase i,A l (f l)) • (LinearMap.proj (f i):(Fin k→E) →ₗ[E] E)
  update:=by
    intro A i x
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
      smul_eq_mul,det,update_prod,mul_comm]
  repeated:=fun A _ _ hn he => det_repeated A hn he
def jets (M:Fin k→Fin k→E[X]) (x:E) (m:Nat):Square E k :=
  fun i j => Orbit.taylor (M i j) x m
theorem coefficient_det (M:Fin k→Fin k→E[X]) (x:E) (m:Nat) :
    coefficient (alternating E k) (jets M x) m=Orbit.taylor (det M) x m:=by
  have he:(det M).comp (X+C x)=det (fun i j => (M i j).comp (X+C x)) :=
    det_map M (compRingHom (X+C x))
  rw [Orbit.taylor,he]
  simp only [coefficient,jets,Orbit.taylor,alternating,det,finsetSum_coeff,product_coeff]
  rw [sum_comm]
omit [CharP E 2] in
theorem constant_jet (p:E[X]) (x:E):Orbit.taylor p x 0=p.eval x:=by
  rw [Orbit.taylor,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_C,eval_X,zero_add]
omit [CharP E 2] in
theorem taylor_mul (p q:E[X]) (x:E) (m:Nat) :
    Orbit.taylor (p*q) x m =
      ∑ i∈range (m+1),Orbit.taylor p x i * Orbit.taylor q x (m-i):=by
  rw [Orbit.taylor,mul_comp,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECJets
section SourceQuadECSectionChart
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
variable [CharP E 2]
theorem det_product {I:Type} [Fintype I] (A B:I→I→E) :
    det (fun i j => ∑ t,A i t * B t j)=det A * det B:=by
  have expand:det (fun i j => ∑ t,A i t * B t j) =
      ∑ w:I→I,(∏ i,A i (w i)) * det (B ∘ w):=by
    simp only [det,Fintype.prod_sum (κ:=fun _:I => I),prod_mul_distrib,
      Function.comp_apply,mul_sum]
    rw [sum_comm]
  rw [expand]
  have hs : ∑ w∈injections I I,(∏ i,A i (w i)) * det (B ∘ w) =
      ∑ w:I→I,(∏ i,A i (w i)) * det (B ∘ w):=by
    apply sum_subset (subset_univ _)
    intro w _ hw
    rw [inj_mem] at hw
    unfold Function.Injective at hw
    push Not at hw
    obtain ⟨i,j,he,hne⟩:=hw
    rw [det_repeated (B ∘ w) hne (congrArg B he),mul_zero]
  rw [← hs]
  change _=(∑ w∈injections I I,∏ i,A i (w i)) * det B
  rw [sum_mul]
  apply sum_congr rfl
  intro w hw
  let b:=Equiv.ofBijective w
    ((Fintype.bijective_iff_injective_and_card w).mpr ⟨(inj_mem _).mp hw,rfl⟩)
  exact congrArg (_ * ·) (det_reindex B b)
abbrev Axis (k:Nat):=Fin k→Fin 65536
def minorMatrix (x:Tuple E k) (a:Axis k):Square E k:=fun i t => x t (a i)
def minors (x:Tuple E k):=plucker (alternating E k) x
theorem minors_apply (x:Tuple E k) (a:Axis k):minors x a=det (minorMatrix x a):=rfl
def chart (y:Coordinates E k) (a:Axis k):Tuple E k :=
  fun i j => y (Function.update a i j)
theorem chart_entry (x:Tuple E k) (a:Axis k) (i:Fin k) (j:Fin 65536) :
    chart (minors x) a i j=det (Function.update (minorMatrix x a) i (fun t => x t j)):=by
  rw [chart,minors_apply]
  congr 1
  funext l t
  by_cases h:l=i
  · subst l
    simp only [minorMatrix,Function.update_self]
  · simp only [minorMatrix,Function.update_of_ne h]
theorem reconstruct (x:Tuple E k) (a:Axis k) (j:Fin 65536) (t:Fin k) :
    ∑ i,chart (minors x) a i j * x t (a i)=minors x a * x t j:=by
  simp only [chart_entry,minors_apply]
  exact cramer (minorMatrix x a) (fun t => x t j) rfl t
theorem chart_identity (x:Tuple E k) (a r:Axis k) :
    minors (chart (minors x) a) r * minors x a=(minors x a) ^ k * minors x r:=by
  rw [minors_apply (chart _ _),minors_apply x a,← det_product]
  have he (i t:Fin k) :
      ∑ l,minorMatrix (chart (minors x) a) r i l * minorMatrix x a l t =
        minors x a * minorMatrix x r i t:=reconstruct x a (r i) t
  simp only [he,det,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← mul_sum]
  rfl
theorem minor_independent (x:Tuple E k) (a:Axis k) (h:minors x a≠0) :
    LinearIndependent E x:=by
  apply of_selected a
  apply perm_independent
  have ht:=det_transpose (minorMatrix x a) rfl
  exact fun hz => h (ht.symm.trans hz)
theorem minor_exists [Fintype E] (x:Tuple E k) (h:LinearIndependent E x) :
    ∃ a,minors x a≠0:=by
  obtain ⟨a,ha⟩:=select x h
  have ht:=det_transpose (minorMatrix x a) rfl
  exact ⟨a,fun hz => perm_ne_zero _ rfl ha (ht.trans hz)⟩
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionChart
section SourceQuadECSectionSpan
namespace Lvm6.ProjectedCode.Width25.Geometry.EC
open Finset High Window
open scoped Classical
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace SectionCuts
variable {H E:Type} [Field H] [Field E] {k:Nat}
namespace Growth
variable {I J X:Type}
theorem compare [Fintype I] [Fintype J] [Fintype E]
    (u:I→X→E) (v:J→X→E)
    (hu:LinearIndependent E u) (hv : ∀ i,u i∈Submodule.span E (Set.range v)) :
    Fintype.card I≤Fintype.card J:=by
  have hm (a:I→E) :
      ∃ c:J→E,∑ j,c j • v j = ∑ i,a i • u i :=
    (Submodule.mem_span_range_iff_exists_fun E).mp
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hv i))
  choose g hg using hm
  have hi:Function.Injective g:=by
    intro a b he
    apply funext
    apply Fintype.linearIndependent_iffₛ.mp hu
    rw [← hg,← hg,he]
  have h:=Fintype.card_le_of_injective g hi
  simp only [Fintype.card_fun] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h
theorem independent_mul [Fintype I] (u:I→X→E) (hu:LinearIndependent E u)
    (f:X→E) (hf : ∀ x,f x≠0) :
    LinearIndependent E (fun i x => f x * u i x):=by
  rw [Fintype.linearIndependent_iff] at *
  intro a ha
  apply hu
  funext x
  have ht:=congrFun ha x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_left_comm (a _),← mul_sum,
    Pi.zero_apply] at ht
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact (mul_eq_zero.mp ht).resolve_left (hf x)
theorem product_span [Fintype I] (u:I→X→E) (v:J→X→E)
    (f:X→E) (h:f∈Submodule.span E (Set.range u)) (j:J) :
    (fun x => f x * v j x) ∈
      Submodule.span E (Set.range (fun z:I × J => fun x => u z.1 x * v z.2 x)):=by
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun E).mp h
  have he:(fun x => f x * v j x) = ∑ i,c i • (fun x => u i x * v j x):=by
    funext x
    simp only [← hc,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
  rw [he]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)
abbrev Slots (b d:Nat):=Fin b × Fin d
abbrev Powers (J:Type) (n:Nat):=J→Fin (n+1)
variable {b d:Nat}
def frequency (g:Slots b d→Option J):Powers J (b*d) :=
  fun j => ⟨(univ.filter fun i => g i=some j).card,Nat.lt_succ_of_le
    ((card_le_univ _).trans_eq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]))⟩
theorem compress [Fintype J] (g:Slots b d→Option J) (x:J→E) :
    ∏ s,(g s).elim 1 x = ∏ j,(x j) ^ (frequency g j).val:=by
  have he:=prod_fiberwise_of_maps_to' (s:=univ) (t:=univ) (g:=g)
    (fun _ _ => mem_univ _) (fun z => z.elim 1 x)
  rw [← he,Fintype.prod_option]
  simp only [Option.elim_none,Option.elim_some,prod_const,one_pow,one_mul]
  rfl
end Growth
end SectionCuts
end
end Lvm6.ProjectedCode.Width25.Geometry.EC
end SourceQuadECSectionSpan
end
