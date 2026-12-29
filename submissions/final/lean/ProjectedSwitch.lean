import ProjectedPackStage
import ProjectedTerminalWeights
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
abbrev Row:=Fin 65536→E2
abbrev Message:=Group E2 16 4096
abbrev Middle:=ProjectedCode.Rows K (2^21) 4096
abbrev Valid (r:Middle):=ProjectedCode.Scalar r 12905 3367 5171
abbrev Word:=Group E2 16 (2^21)
abbrev Partial:=Fin (2^21)→Option (Fin 16→E2)
abbrev Decoder:=(Fin (2^21)→E2) →ₗ[E2] (Fin 4096→E2)
abbrev Site:=Fin (2^22)
abbrev Point:=Fin 16→E2
abbrev Points:=Point × Point
def flat:Fin 4096 × Fin 16 ≃ Fin 65536:=finProdFinEquiv
def reshape:Row ≃ Message where
  toFun x i j:=x (flat (j,i))
  invFun m t:=m (flat.symm t).2 (flat.symm t).1
  left_inv x:=by funext t; simp
  right_inv m:=by funext i j; simp
theorem index (x:Row) (i:Fin 16) (j:Fin 4096) :
    reshape x i j=x ⟨i.val + 16*j.val,by omega⟩:=rfl
def inner (u v:Row) := ∑ i,u i * v i
theorem reshape_score (u v:Row) :
    score (reshape u) (reshape v)=inner u v:=by
  rw [inner,← Equiv.sum_comp flat,Fintype.sum_prod_type]
  rfl
def coords:E2 ≃ (Fin 2→K) where
  toFun x:=ProjectedPack.limb x
  invFun y:=ProjectedPack.pair (y 0) (y 1)
  left_inv x:=ProjectedPack.pair_convert x
  right_inv y:=by funext i; fin_cases i <;> simp [ProjectedPack.limb]
theorem coords_scale (a:K) (x:E2) (i:Fin 2) :
    coords (algebraMap K E2 a * x) i=a * coords x i:=by
  change ProjectedPack.limb ((⟨a,0⟩:E2)*x) i=a * ProjectedPack.limb x i
  unfold ProjectedPack.limb
  split <;> simp [ProjectedPack.convert]
  ring
def limb (i:Fin 2):E2 →+ K where
  toFun x:=coords x i
  map_zero':=by change ProjectedPack.limb 0 _=0; simp [ProjectedPack.limb,ProjectedPack.convert]
  map_add' x y:=ProjectedPack.limb_add x y i
section Linear
variable {n k:ℕ}
def coefs (r:ProjectedCode.Rows K n k) (j:Fin n) (t:Fin k):E2 :=
  algebraMap K E2 (r j (Pi.single t 1))
def linear (r:ProjectedCode.Rows K n k):(Fin k→E2) →ₗ[E2] (Fin n→E2) where
  toFun x j := ∑ t,coefs r j t * x t
  map_add' x y:=by funext j; simp [mul_add,sum_add_distrib]
  map_smul' a x:=by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
def code (r:Middle):=LinearMap.range (linear r)
def encoded (r:Middle) (m:Message):Word:=fun i => linear r (m i)
def encode (r:Middle) (x:Row) (j:Fin (2^21)) (i:Fin 16) :=
  encoded r (reshape x) i j
private theorem decompose (x:Fin k→K) :
    x = ∑ i:Fin k,x i • (Pi.single i (1:K):Fin k→K):=by
  funext j
  simp [Pi.single_apply]
private theorem extended (r:ProjectedCode.Rows K n k) (x:Fin k→E2) (j:Fin n) :
    ProjectedCode.extendOne r coords x j = ∑ t,coefs r j t * x t:=by
  apply coords.injective
  funext i
  simp only [ProjectedCode.extendOne,Equiv.apply_symm_apply]
  change _=limb i _
  rw [map_sum]
  conv => lhs; rw [decompose (fun t => coords (x t) i),map_sum]
  apply sum_congr rfl
  intro t _
  rw [map_smul,smul_eq_mul,mul_comm]
  exact (coords_scale _ _ i).symm
theorem linear_eq (r:ProjectedCode.Rows K n k) :
    (linear r:(Fin k→E2)→Fin n→E2)=ProjectedCode.extendOne r coords:=by
  funext x j
  exact (extended r x j).symm
private theorem scalar_at {B:Type} {Ω:Finset (Fin n)} {y c:Fin n→B} {j:Fin n}
    (h:j∈scalarAgree Ω y c):c j=y j:=(mem_filter.mp h).2
theorem range_list {r:ProjectedCode.Rows K n k} {A L z:ℕ}
    (hr:ProjectedCode.Whole (linear r) A L z) :
    listBound (LinearMap.range (linear r)) A L:=by
  intro y
  let C:=LinearMap.range (linear r)
  have h : ∀ c∈(C:Set (Fin n→E2)),∃ x,∀ j,linear r x ((Equiv.refl _) j)=c j:=by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,fun _ => rfl⟩
  refine (card_le_card ?_).trans (ProjectedCode.wordList (Equiv.refl _) _ hr (C:Set _) h y)
  intro c hc
  obtain ⟨h₁,h₂⟩:=(mem_filter.mp hc).2
  refine mem_filter.mpr ⟨mem_univ _,h₁,h₂.trans (card_le_card ?_)⟩
  intro j hj
  exact mem_filter.mpr ⟨mem_univ _,scalar_at hj⟩
theorem range_identified {r:ProjectedCode.Rows K n k} {A L z t:ℕ}
    (hr:ProjectedCode.Whole (linear r) A L z) (ht:z < t) :
    determines (LinearMap.range (linear r)) t:=by
  rintro S hs _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ he
  exact congrArg _ (hr.unique x y S (lt_of_lt_of_le ht hs) he)
theorem range_inverse {r:ProjectedCode.Rows K n k} {A L z:ℕ}
    (hr:ProjectedCode.Whole (linear r) A L z) (hz:z < n) :
    ∃ D:(Fin n→E2) →ₗ[E2] (Fin k→E2),Function.LeftInverse D (linear r):=by
  have hi:Function.Injective (linear r):=by
    intro x y he
    exact hr.unique x y univ (by simpa using hz) (fun j _ => congrFun he j)
  obtain ⟨D,hD⟩:=LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨D,fun x => DFunLike.congr_fun hD x⟩
end Linear
theorem single {r:Middle} (hr:Valid r) :
    ProjectedCode.Whole (linear r) 12905 3367 5171:=by
  rw [linear_eq]
  exact ProjectedCode.single hr (by rw [BF64.card_bf64];decide) coords
theorem stage_certificate {r:Middle} (hr:Valid r) :
    listBound (code r) 12905 3367∧determines (code r) 12905 ∧
    ∃ D:Decoder,Function.LeftInverse D (linear r):=by
  have h:=single hr
  exact ⟨range_list h,range_identified h (by decide),range_inverse h (by decide)⟩
def sites (Y:Partial):Finset (Fin (2^21)):=univ.filter fun j => (Y j).isSome
def received (Y:Partial):Word:=fun i j => (Y j).getD 0 i
def candidates (r:Middle) (Y:Partial):Finset Row :=
  letI:Fintype Row:=Fintype.ofFinite _
  univ.filter fun x => 12905≤(ProjectedCode.support (encode r) x Y).card
theorem member {r:Middle} {Y:Partial} {x:Row} :
    x∈candidates r Y↔12905≤(ProjectedCode.support (encode r) x Y).card:=by
  simp only [candidates,mem_filter,mem_univ,true_and]
theorem whole {r:Middle} (hr:Valid r) :
    ProjectedCode.Whole (encode r) 12905 3367 5171:=by
  have h:=ProjectedCode.middle BF64.card_bf64 hr coords 16
  have e:encode r=fun x => ProjectedCode.extend r coords 16 (reshape x):=by
    funext x j i
    simp only [encode,encoded,linear_eq]
    rfl
  rw [e]
  exact ⟨fun x y hne => h.distance _ _ (reshape.injective.ne hne),
    fun y f hf => h.list y (reshape ∘ f) (reshape.injective.comp hf)⟩
theorem list_size {r:Middle} (hr:Valid r) (Y:Partial) :
    (candidates r Y).card≤3367:=(whole hr).card_le Y _ fun _ h => member.mp h
theorem positions (r:Middle) (Y:Partial) (x:Row) :
    agree (sites Y) (received Y) (encoded r (reshape x))=ProjectedCode.support (encode r) x Y:=by
  ext j
  rw [coord,sites,mem_filter,ProjectedCode.support,mem_filter]
  simp only [mem_univ,true_and,received]
  cases Y j with
  | none => simp
  | some p => simp [funext_iff,encode]
variable {r:Middle} {Y:Partial} {D:Decoder}
theorem unpack_encoded (hd:Function.LeftInverse D (linear r)) (x:Row) :
    unpackRows D (encoded r (reshape x))=reshape x:=by
  funext i
  exact hd (reshape x i)
def flatten (D:Decoder) (W:Word):=reshape.symm (unpackRows D W)
theorem encoded_flatten (hd:Function.LeftInverse D (linear r))
    {W:Word} (hw : ∀ i,W i∈code r):encoded r (reshape (flatten D W))=W:=by
  rw [flatten,Equiv.apply_symm_apply]
  funext i
  obtain ⟨x,hx⟩:=hw i
  change linear r (D (W i))=W i
  rw [← hx,hd x]
def initial (Y:Partial) (w:Row) (σ:E2):State E2 16 4096 (2^21) where
  Y:=received Y
  a:=reshape w
  σ:=σ
theorem initial_encoded (hd:Function.LeftInverse D (linear r)) (x w:Row) (σ:E2) :
    valid (code r) (sites Y) 12905 D (initial Y w σ) (encoded r (reshape x)) ↔
      x∈candidates r Y∧inner w x=σ:=by
  have hc : ∀ i,encoded r (reshape x) i∈code r:=fun i => ⟨reshape x i,rfl⟩
  rw [valid,and_iff_right hc,unpack_encoded hd,member,← positions,← reshape_score]
  rfl
theorem initial_valid (hd:Function.LeftInverse D (linear r)) (W:Word) (w:Row) (σ:E2) :
    valid (code r) (sites Y) 12905 D (initial Y w σ) W ↔
      encoded r (reshape (flatten D W))=W∧flatten D W∈candidates r Y ∧
      inner w (flatten D W)=σ:=by
  constructor
  · intro h
    have he:=encoded_flatten hd h.1
    refine ⟨he,(initial_encoded hd _ _ _).mp ?_⟩
    rwa [he]
  · rintro ⟨he,h⟩
    have hv:=(initial_encoded hd _ _ _).mpr h
    rwa [he] at hv
end
end Lvm6.ProjectedSwitch
