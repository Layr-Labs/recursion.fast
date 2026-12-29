import RecursionFast.Contract
import QuadClaim
import QuadPair
import RecursionFast.Library.Words

-- ProjectedSix.lean
section
namespace ProjectedSix
open Finset
set_option maxHeartbeats 14000000
set_option maxRecDepth 6000
theorem agree_on_small_set {α β:Type} [DecidableEq β] (f:α→β→Bool)
    (s:Finset β) (t:Finset α) (h:2^s.card < t.card) :
    ∃ x∈t,∃ y∈t,x≠y ∧ ∀ i∈s,f x i=f y i:=by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp at h
    obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp h
    exact ⟨x,hx,y,hy,hxy,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.pow_succ] at h
    let A:=t.filter (fun x => f x i=true)
    let B:=t.filter (fun x => ¬ f x i=true)
    have cnt:A.card + B.card=t.card :=
      card_filter_add_card_filter_not (s:=t) (fun x => f x i=true)
    have w : ∃ b:Bool,2^s.card < (t.filter (fun x => f x i=b)).card:=by
      by_cases ht:2^s.card < A.card
      · exact ⟨true,ht⟩
      · refine ⟨false,?_⟩
        have hb:2^s.card < B.card:=by omega
        simpa [B] using hb
    obtain ⟨b,hb⟩:=w
    obtain ⟨x,hx,y,hy,hxy,hEq⟩:=ih _ hb
    obtain ⟨hx',hxb⟩:=mem_filter.mp hx
    obtain ⟨hy',hyb⟩:=mem_filter.mp hy
    refine ⟨x,hx',y,hy',hxy,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · exact hxb.trans hyb.symm
    · exact hEq j hj'
def mask (i:Fin 64):Nat :=
  ([0,6148914691236517205,7378697629483820646,3689348814741910323,8680820740569200760,3255307777713450285,2170205185142300190,5425512962855750475,9187483429707480960,3086420214667356885,1866207571659332070,5526845500683406515,574217714356717560,5957508786450944685,7034167000869790110,3804192357613253835,9223231301513871360,3074504257398560085,1844758848575497830,5533995075044684595,542675474527549560,5968022866394000685,7053092344767290910,3797883909647420235,36028247271538560,6136905275479337685,7357080681120897510,3696554464196218035,8649031110623725560,3265904321028608685,2189278963109585310,5419155036866655435,9223372034707292160,3074457346334086485,1844674408659445350,5534023221683368755,542551298180413560,5968064258509712685,7053166850575572510,3797859074377993035,35888609278066560,6136951821477161685,7357164463916980710,3696526536597523635,8649154320617965560,3265863251030528685,2189205037113041310,5419179678865503435,140737488322560,6148867778740409685,7378613186990827110,3689376962239574835,8680696560432445560,3255349171092368685,2170279693224353310,5425488126828399435,9187343787452530560,3086466762085673685,1866291357012302310,5526817572232416435,574340928111085560,5957467715199488685,7034093072617169310,3804217000364127435]:List Nat)[i.val]?.getD 0
def selected (i:Fin 64):Finset (Fin 63) :=
  univ.filter fun x => (mask i).testBit x.val=true
def apart (i j:Fin 64):Fin 64 :=
  ⟨(i.val ^^^ j.val) % 64,Nat.mod_lt _ (by decide)⟩
theorem difference : ∀ x y:Fin 64,x≠y →
    apart x y≠0∧mask (apart x y)=mask x ^^^ mask y:=by decide +kernel
theorem thirty_two : ∀ i:Fin 64,i≠0→(selected i).card=32:=by decide +kernel
theorem five_cover (damaged:Finset (Fin 63)) (h:damaged.card≤5) :
    ∃ i:Fin 64,i≠0∧(selected i).card=32∧Disjoint (selected i) damaged:=by
  have small:2^damaged.card < (univ:Finset (Fin 64)).card:=by
    rw [card_univ,Fintype.card_fin]
    have e:=Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega
  obtain ⟨x,_,y,_,hxy,hEq⟩:=agree_on_small_set (fun i j => (mask i).testBit j.val) damaged univ small
  obtain ⟨hi,hm⟩:=difference x y hxy
  refine ⟨apart x y,hi,thirty_two _ hi,disjoint_left.mpr ?_⟩
  intro j hj hdam
  have q:=(mem_filter.mp hj).2
  rw [hm,Nat.testBit_xor,hEq j hdam] at q
  simp at q
theorem supplies:63*11≤1052 + 5∧32*11=352∧352-5 > 338:=by decide +kernel
end ProjectedSix
end

-- ProjectedFive.lean
section
namespace ProjectedFive
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
theorem agree_on_small_set {α β:Type} [DecidableEq β] (f:α→β→Bool)
    (s:Finset β) (t:Finset α) (h:2^s.card < t.card) :
    ∃ x∈t,∃ y∈t,x≠y ∧ ∀ i∈s,f x i=f y i:=by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    simp at h
    obtain ⟨x,hx,y,hy,hxy⟩:=one_lt_card.mp h
    exact ⟨x,hx,y,hy,hxy,by simp⟩
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.pow_succ] at h
    let A:=t.filter (fun x => f x i=true)
    let B:=t.filter (fun x => ¬ f x i=true)
    have cnt:A.card + B.card=t.card :=
      card_filter_add_card_filter_not (s:=t) (fun x => f x i=true)
    have w : ∃ b:Bool,2^s.card < (t.filter (fun x => f x i=b)).card:=by
      by_cases ht:2^s.card < A.card
      · exact ⟨true,ht⟩
      · refine ⟨false,?_⟩
        have hb:2^s.card < B.card:=by omega
        simpa [B] using hb
    obtain ⟨b,hb⟩:=w
    obtain ⟨x,hx,y,hy,hxy,hEq⟩:=ih _ hb
    obtain ⟨hx',hxb⟩:=mem_filter.mp hx
    obtain ⟨hy',hyb⟩:=mem_filter.mp hy
    refine ⟨x,hx',y,hy',hxy,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · exact hxb.trans hyb.symm
    · exact hEq j hj'
def mask (i:Fin 32):Nat :=
  ([0,1431655765,1717986918,858993459,2021161080,757935405,505290270,1263225675,2139127680,718613205,434510310,1286818995,133695480,1387090605,1637769630,885732555,2147450880,715838805,429516390,1288483635,126351480,1389538605,1642176030,884263755,8388480,1428859605,1712953830,860671155,2013759480,760402605,509731230,1261745355]:List Nat)[i.val]?.getD 0
def selected (i:Fin 32):Finset (Fin 31) :=
  univ.filter fun x => (mask i).testBit x.val=true
def apart (i j:Fin 32):Fin 32 :=
  ⟨(i.val ^^^ j.val) % 32,Nat.mod_lt _ (by decide)⟩
theorem difference : ∀ x y:Fin 32,x≠y →
    apart x y≠0∧mask (apart x y)=mask x ^^^ mask y:=by decide +kernel
theorem sixteen : ∀ i:Fin 32,i≠0→(selected i).card=16:=by decide +kernel
theorem four_cover (damaged:Finset (Fin 31)) (h:damaged.card≤4) :
    ∃ i:Fin 32,i≠0∧(selected i).card=16∧Disjoint (selected i) damaged:=by
  have small:2^damaged.card < (univ:Finset (Fin 32)).card:=by
    rw [card_univ,Fintype.card_fin]
    have e:=Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega
  obtain ⟨x,_,y,_,hxy,hEq⟩:=agree_on_small_set (fun i j => (mask i).testBit j.val) damaged univ small
  obtain ⟨hi,hm⟩:=difference x y hxy
  refine ⟨apart x y,hi,sixteen _ hi,disjoint_left.mpr ?_⟩
  intro j hj hdam
  have q:=(mem_filter.mp hj).2
  rw [hm,Nat.testBit_xor,hEq j hdam] at q
  simp at q
theorem supplies:31*318≤12081 + 4∧16*318=5088∧5088-4 > 5074 ∧
    31*324=10044∧16*324=5184∧5184-4 > 5171:=by decide +kernel
end ProjectedFive
end

-- ProjectedRecovery.lean
section
namespace ProjectedRecovery
open Finset
variable {G:Type} [DecidableEq G]
def rows (s:Finset G) (m:Nat):Finset (G × Nat) :=
  s.biUnion (fun g => (range m).image (fun i => (g,i)))
@[simp] theorem in_rows (g:G) (i m:Nat) (s:Finset G) :
    (g,i)∈rows s m↔g∈s∧i < m:=by
  simp [rows,mem_biUnion,mem_image]
theorem row_count (s:Finset G) (m:Nat):(rows s m).card=s.card * m:=by
  induction s using Finset.induction_on with
  | empty => simp [rows]
  | @insert g s h ih =>
    let block:=(range m).image (fun i => (g,i))
    have e:rows (insert g s) m=block∪rows s m:=by
      ext ⟨a,i⟩
      simp [block]
      grind
    have d:Disjoint block (rows s m):=by
      apply disjoint_left.mpr
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_image.mp hx
      simp [h]
    have c:block.card=m:=by
      unfold block
      rw [card_image_of_injective _ (by intro i j h; exact (Prod.mk.inj h).2),card_range]
    rw [e,card_union_of_disjoint d,c,ih,card_insert_of_notMem h,Nat.add_mul]
    omega
theorem consistent_unique {Message Symbol:Type} (encode:Message→G × Nat→Symbol)
    (received:G × Nat→Symbol) (truth candidate:Message) (z m:Nat)
    (zeroCap : ∀ u v (s:Finset (G × Nat)),(∀ i∈s,i.2 < m)→z < s.card →
      (∀ i∈s,encode u i=encode v i)→u=v)
    (bad:Finset (G × Nat)) (good : ∀ i∉bad,i.2 < m→ received i=encode truth i)
    (groups:Finset G) (large:z + bad.card < groups.card * m)
    (solved : ∀ i∈rows groups m,encode candidate i=received i) :
    candidate=truth:=by
  apply zeroCap candidate truth (rows groups m \ bad)
  · rintro ⟨g,i⟩ hi
    exact ((in_rows g i m groups).mp (mem_sdiff.mp hi).1).2
  · have hc:=le_card_sdiff bad (rows groups m)
    rw [row_count] at hc
    omega
  rintro ⟨g,i⟩ hi
  obtain ⟨h,h'⟩:=mem_sdiff.mp hi
  exact (solved (g,i) h).trans (good (g,i) h' ((in_rows _ _ _ _).mp h).2)
end ProjectedRecovery
end

-- QuadDecode.lean
section
section SourceQuadGain
namespace Quad.Gain
open Finset
noncomputable section
variable {F V W I:Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]
structure Word (F V W I:Type) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] where
  sites:Finset I
  enc:I→V →ₗ[F] W
  left:I→W
  right:I→W
variable [DecidableEq W] [DecidableEq I] (w:Word F V W I)
def parent (x y:V) :=
  w.sites.filter fun i => w.enc i x=w.left i∧w.enc i y=w.right i
def child (z:F) (u:V) :=
  w.sites.filter fun i => w.enc i u=w.left i + z • w.right i
def gain (x y:V) (z:F) :=
  child w z (x+z • y) \ parent w x y
omit [DecidableEq I] in
theorem keep (x y:V) (z:F) :
    parent w x y ⊆ child w z (x+z • y):=by
  intro i hi
  obtain ⟨hs,hx,hy⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨hs,by rw [map_add,map_smul,hx,hy]⟩
theorem gain_size (x y:V) (z:F) :
    (gain w x y z).card + (parent w x y).card=(child w z (x+z • y)).card :=
  card_sdiff_add_card_eq_card (keep w x y z)
theorem disjoint (x y:V) (a c:F) (hne:a≠c) :
    Disjoint (gain w x y a) (gain w x y c):=by
  apply Finset.disjoint_left.mpr
  intro i ha hc
  obtain ⟨ha',hp⟩:=mem_sdiff.mp ha
  obtain ⟨hs,he⟩:=mem_filter.mp ha'
  have he':=(mem_filter.mp (mem_sdiff.mp hc).1).2
  rw [map_add,map_smul] at he he'
  have hd:=congrArg₂ (· - ·) he he'
  rw [add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,← sub_smul,← sub_smul] at hd
  have hy:=smul_right_injective W (sub_ne_zero.mpr hne) hd
  rw [hy] at he
  exact hp (mem_filter.mpr ⟨hs,add_right_cancel he,hy⟩)
theorem total (x y:V) (T:Finset F) (m:Nat)
    (h : ∀ z∈T,m≤(gain w x y z).card) :
    T.card*m + (parent w x y).card≤w.sites.card:=by
  have hsub:T.biUnion (gain w x y) ⊆ w.sites \ parent w x y:=by
    intro i hi
    obtain ⟨z,_,hz⟩:=mem_biUnion.mp hi
    obtain ⟨hu,hp⟩:=mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hu).1,hp⟩
  have hsum:=card_le_card hsub
  rw [card_biUnion (fun a _ c _ hne => disjoint w x y a c hne)] at hsum
  have hc:=(sum_le_sum h).trans hsum
  rw [sum_const,smul_eq_mul] at hc
  exact (Nat.add_le_add_right hc _).trans_eq
    (card_sdiff_add_card_eq_card (filter_subset _ _))
def limit (n a d:Nat):=(n-a+1+d)/(d+1)
theorem small (x y:V) (T:Finset F) (a d:Nat)
    (hp:(parent w x y).card < a)
    (h : ∀ z∈T,a+d≤(child w z (x+z • y)).card) :
    T.card≤limit w.sites.card a d:=by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  let m:=a - (parent w x y).card - 1
  have ht:=total w x y T (d+1+m) (by
    intro z hz
    have:=gain_size w x y z
    have:=h z hz
    unfold m
    omega)
  rw [mul_add] at ht
  have hu:m≤T.card * m:=by
    simpa using Nat.mul_le_mul_right m hpos
  apply (Nat.le_div_iff_mul_le (by omega:0 < d+1)).mpr
  unfold m at *
  omega
theorem large (x y:V) (T:Finset F) (a d:Nat)
    (hp:a≤(parent w x y).card)
    (h : ∀ z∈T,d < (gain w x y z).card) :
    T.card≤limit w.sites.card a d:=by
  have ht:=total w x y T (d+1) h
  apply (Nat.le_div_iff_mul_le (by omega:0 < d+1)).mpr
  omega
end
end Quad.Gain
end SourceQuadGain
section SourceQuadFold
namespace Quad.Fold
open Finset Gain Claim
noncomputable section
open scoped Classical
variable {F V W I:Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [DecidableEq I] [DecidableEq W] {b:Nat}
variable (w:Word F V W I) (p:Round F V b)
def possible (a d:Nat) (z:F) (u:V) :=
  a+d≤(child w z u).card∧matchesChild p z u
def scalars (a d:Nat) :=
  univ.filter fun z => ∃ u,possible w p a d z u
def aligned (a d H:Nat) :=
  H < (scalars w p a d).card →
    ∃ x y,∀ z u,possible w p a d z u→u=x + z • y
def predecessor (a d:Nat) (z:F) (u:V) :=
  ∃ x y,u=x + z • y∧a≤(parent w x y).card ∧
    matchesParent p x y∧p.L x + p.R y=p.sigma ∧
    (child w z u \ parent w x y).card≤d
theorem scalar_step (a d H:Nat) (hh:0 < H)
    (hlim:limit w.sites.card a d≤H) (hl:aligned w p a d H) :
    ∃ E:Finset F,E.card≤H+2 ∧ ∀ z∉E,∀ u,
      possible w p a d z u→scalarError p z u=0→predecessor w p a d z u:=by
  by_cases hc:(scalars w p a d).card≤H
  · refine ⟨scalars w p a d,hc.trans (by omega),?_⟩
    intro z hz u hu
    exact False.elim (hz (mem_filter.mpr ⟨mem_univ _,u,hu⟩))
  have ht:=Nat.lt_of_not_le hc
  obtain ⟨x,y,he⟩:=hl ht
  have hline : ∀ z∈scalars w p a d,possible w p a d z (x+z • y):=by
    intro z hz
    obtain ⟨u,hu⟩:=(mem_filter.mp hz).2
    exact (he z u hu) ▸ hu
  have hp:a≤(parent w x y).card:=by
    by_contra! h
    exact hc ((small w x y (scalars w p a d) a d h (fun z hz => (hline z hz).1)).trans hlim)
  obtain ⟨z₁,h₁,z₂,h₂,hn⟩:=one_lt_card.mp
    (show 1 < (scalars w p a d).card by omega)
  have hmatch:=from_two p x y z₁ z₂ hn (hline z₁ h₁).2 (hline z₂ h₂).2
  let T:=univ.filter fun z => d < (gain w x y z).card
  have hT:T.card≤H :=
    (large w x y T a d hp (fun _ h => (mem_filter.mp h).2)).trans hlim
  obtain ⟨R,hR,hr⟩:=scalar p x y
  refine ⟨T∪R,(card_union_le T R).trans (Nat.add_le_add hT hR),?_⟩
  intro z hz u hu hs
  have hn:=he z u hu
  subst u
  have h₃:z∉T:=fun h => hz (mem_union.mpr (Or.inl h))
  have h₄:z∉R:=fun h => hz (mem_union.mpr (Or.inr h))
  refine ⟨x,y,rfl,hp,hmatch,hr z h₄ hs,?_⟩
  exact Nat.le_of_not_lt (fun h => h₃ (mem_filter.mpr ⟨mem_univ _,h⟩))
theorem one_fold (a d H L:Nat) (hh:0 < H)
    (hlim:limit w.sites.card a d≤H) (hl:aligned w p a d H)
    (U:F→Finset V) (hu : ∀ z,(U z).card≤L)
    (hall : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    ∃ E:Finset F,E.card≤H+2 ∧ ∀ z∉E,
      ∃ B:Finset F,B.card≤L*b ∧ ∀ beta∉B,∀ u,
        a+d≤(child w z u).card→ outgoing p z beta u→predecessor w p a d z u:=by
  obtain ⟨E,he,hs⟩:=scalar_step w p a d H hh hlim hl
  refine ⟨E,he,?_⟩
  intro z hz
  obtain ⟨B,hb,hr⟩:=batch p (U z) z
  refine ⟨B,hb.trans (Nat.mul_le_mul_right _ (hu z)),?_⟩
  intro beta hbeta u ha ho
  obtain ⟨ht,hp⟩:=hr beta hbeta u (hall z u ha) ho
  exact hs z hz u ⟨ha,hp⟩ ht
end
end Quad.Fold
end SourceQuadFold
section SourceQuadLines
namespace Quad.Lines
open Finset
noncomputable section
open scoped Classical
variable {F V:Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
def fits (f:F→V) (S:Finset F) := ∃ x y:V,∀ i∈S,f i=x + i • y
def pairslope (f:F→V) (a b:F):=(b-a)⁻¹ • (f b - f a)
def predict (f:F→V) (a b i:F):=f a + (i-a) • pairslope f a b
omit [DecidableEq F] in
theorem slope (f:F→V) {a b:F} (hn:a≠b) (x y:V)
    (ha:f a=x+a • y) (hb:f b=x+b • y) :
    pairslope f a b=y:=by
  rw [pairslope,ha,hb,add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀
    (sub_ne_zero.mpr hn.symm)]
omit [DecidableEq F] in
theorem predict_ok (f:F→V) {a b:F} (hn:a≠b) (x y:V)
    (ha:f a=x+a • y) (hb:f b=x+b • y) (i:F) :
    predict f a b i=x+i • y:=by
  rw [predict,slope f hn x y ha hb,ha,sub_smul]
  abel
def crooked (f:F→V) (S:Finset F) :=
  (S.powersetCard 3).filter fun T => ¬ fits f T
omit [DecidableEq F] in
theorem realize {f:F→V} {S:Finset F} {a b:F}
    (h : ∀ i∈S,f i=predict f a b i):fits f S:=by
  refine ⟨f a-a • pairslope f a b,pairslope f a b,?_⟩
  intro i hi
  rw [h i hi,predict,sub_smul]
  abel
omit [Field F] in
theorem triple_size {a b c:F} (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    ({a,b,c}:Finset F).card=3:=by simp [hab,hac,hbc]
theorem seed {f:F→V} {S:Finset F} (h : ¬ fits f S) (hs:1 < S.card) :
    ∃ T,T ⊆ S∧T.card=3 ∧ ¬ fits f T:=by
  obtain ⟨a,ha,b,hb,hn⟩:=one_lt_card.mp hs
  have hc : ¬ ∀ i∈S,f i=predict f a b i:=fun he => h (realize he)
  push Not at hc
  obtain ⟨c,hc,he⟩:=hc
  have hac:a≠c:=by rintro rfl; exact he (by simp [predict])
  have hbc:b≠c:=by
    rintro rfl
    apply he
    rw [predict,pairslope,smul_inv_smul₀ (sub_ne_zero.mpr hn.symm)]
    abel
  refine ⟨{a,b,c},by simp [insert_subset_iff,ha,hb,hc],triple_size hn hac hbc,?_⟩
  rintro ⟨x,y,hxy⟩
  exact he ((hxy c (by simp)).trans (predict_ok f hn x y
    (hxy a (by simp)) (hxy b (by simp)) c).symm)
theorem new_triples {f:F→V} {S:Finset F} (h : ¬ fits f S) (hs:S.Nonempty)
    {z:F} (hz:z∉S) :
    (crooked f S).card + (S.card-1)≤(crooked f (insert z S)).card:=by
  obtain ⟨p,hp⟩:=hs
  let A:=S.filter fun a => pairslope f z a=pairslope f z p
  let B:=S \ A
  have hA:A.Nonempty:=⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
  have hB:B.Nonempty:=by
    by_contra hh
    apply h
    apply realize (a:=z) (b:=p)
    intro i hi
    have hm:i∈A:=by
      by_contra hh'
      exact hh ⟨i,mem_sdiff.mpr ⟨hi,hh'⟩⟩
    have hn:i≠z:=by rintro rfl; exact hz hi
    rw [predict,← (mem_filter.mp hm).2,pairslope,smul_inv_smul₀ (sub_ne_zero.mpr hn)]
    abel
  let g:=fun e:F × F => ({z,e.1,e.2}:Finset F)
  have h₁ : ∀ a∈A,a∈S:=fun _ ha => (mem_filter.mp ha).1
  have h₂ : ∀ b∈B,b∈S∧b∉A:=fun _ hb => mem_sdiff.mp hb
  have inj:Set.InjOn g ↑(A ×ˢ B):=by
    rintro ⟨a,b⟩ he ⟨c,d⟩ he' hh
    obtain ⟨ha,hb⟩:=mem_product.mp he
    obtain ⟨hc,hd⟩:=mem_product.mp he'
    change ({z,a,b}:Finset F)={z,c,d} at hh
    have hca:a=c:=by
      have ht:a∈({z,c,d}:Finset F):=hh ▸ (by simp:a∈({z,a,b}:Finset F))
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|h'|h'
      · exact False.elim (hz (h₁ _ ha))
      · exact h'
      · exact False.elim ((h₂ _ hd).2 (h' ▸ ha))
    have hbd:b=d:=by
      have ht:b∈({z,c,d}:Finset F):=hh ▸ (by simp:b∈({z,a,b}:Finset F))
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|h'|h'
      · exact False.elim (hz (h₂ _ hb).1)
      · exact False.elim ((h₂ _ hb).2 (h'.symm ▸ hc))
      · exact h'
    exact Prod.ext hca hbd
  have sub:crooked f S∪(A ×ˢ B).image g ⊆ crooked f (insert z S):=by
    intro T ht
    rcases mem_union.mp ht with ho|hn
    · obtain ⟨hu,hu'⟩:=mem_filter.mp ho
      obtain ⟨hsub,hc⟩:=mem_powersetCard.mp hu
      exact mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨hsub.trans (subset_insert _ _),hc⟩,hu'⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩:=mem_image.mp hn
    obtain ⟨ha,hb⟩:=mem_product.mp hab
    have has:=h₁ _ ha
    have hbs:=(h₂ _ hb).1
    have hza:z≠a:=fun he => hz (he.symm ▸ has)
    have hzb:z≠b:=fun he => hz (he.symm ▸ hbs)
    have hne:a≠b:=fun he => (h₂ _ hb).2 (he ▸ ha)
    change ({z,a,b}:Finset F)∈_
    refine mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨by simp [insert_subset_iff,has,hbs],triple_size hza hzb hne⟩,?_⟩
    rintro ⟨x,y,hxy⟩
    have he:=slope f hza x y (hxy z (by simp)) (hxy a (by simp))
    have he':=slope f hzb x y (hxy z (by simp)) (hxy b (by simp))
    exact (h₂ _ hb).2 (mem_filter.mpr ⟨hbs,he'.trans
      (he.symm.trans (mem_filter.mp ha).2)⟩)
  have hd:Disjoint (crooked f S) ((A ×ˢ B).image g):=by
    apply Finset.disjoint_left.mpr
    intro T ht hu
    obtain ⟨e,_,rfl⟩:=mem_image.mp hu
    exact hz ((mem_powersetCard.mp (mem_filter.mp ht).1).1 (by simp [g]))
  have hc:=card_le_card sub
  rw [card_union_of_disjoint hd,card_image_of_injOn inj,card_product] at hc
  apply le_trans _ hc
  apply Nat.add_le_add_left
  have ht:B.card + A.card=S.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  have ha:=card_pos.mpr hA
  have hb:=card_pos.mpr hB
  have hu:=Nat.zero_le ((A.card-1)*(B.card-1))
  nlinarith [Nat.sub_add_cancel ha,Nat.sub_add_cancel hb,Nat.sub_add_cancel
    (show 1≤S.card by omega)]
theorem count_from {f:F→V} {T:Finset F} (ht:T.card=3)
    (hn : ¬ fits f T) (S:Finset F) (hs:T ⊆ S) :
    (S.card - 1).choose 2≤(crooked f S).card:=by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he:T=S
    · subst S
      have h:T∈crooked f T:=mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨Subset.rfl,ht⟩,hn⟩
      rw [ht]
      exact (card_pos.mpr ⟨T,h⟩:0 < (crooked f T).card)
    obtain ⟨z,hz,hnt⟩:=exists_of_ssubset (ssubset_of_subset_of_ne hs he)
    have hu:T ⊆ S.erase z:=by
      intro i hi
      exact mem_erase.mpr ⟨fun hij => hnt (hij ▸ hi),hs hi⟩
    have h₀:=ih _ (erase_ssubset hz) hu
    have hc:3≤(S.erase z).card:=ht ▸ card_le_card hu
    have hf : ¬fits f (S.erase z):=by
      rintro ⟨x,y,h⟩
      exact hn ⟨x,y,fun i hi => h i (hu hi)⟩
    have hh:=new_triples hf (card_pos.mp (by omega)) (notMem_erase z S)
    rw [insert_erase hz] at hh
    have heq:(S.card-1).choose 2 =
        ((S.erase z).card - 1).choose 2 + ((S.erase z).card - 1):=by
      rw [← card_erase_of_mem hz]
      have hh':=Nat.choose_succ_succ ((S.erase z).card - 1) 1
      rw [show ((S.erase z).card-1).succ=(S.erase z).card by omega,Nat.choose_one_right,add_comm] at hh'
      exact hh'
    rw [heq]
    exact (Nat.add_le_add_right h₀ _).trans hh
theorem count {f:F→V} {S:Finset F} {H:Nat} (h : ¬ fits f S)
    (hh:1≤H) (hs:H < S.card):H.choose 2≤(crooked f S).card:=by
  obtain ⟨T,ht,hc,hn⟩:=seed h (by omega)
  exact (Nat.choose_le_choose 2 (by omega:H≤S.card-1)).trans (count_from hc hn S ht)
end
end Quad.Lines
end SourceQuadLines
section SourceQuadIncidence
namespace Quad.Incidence
open Finset Lines
noncomputable section
open scoped Classical
theorem many {T Ω:Type} [Fintype Ω] [DecidableEq Ω] (S:Finset T)
    (A:T→Finset Ω) (D n k:Nat) (h : ∀ t∈S,(A t).card * D≤n) :
    (univ.filter fun o => k≤(S.filter fun t => o∈A t).card).card * k * D ≤
    S.card * n:=by
  let f:=fun o => (S.filter fun t => o∈A t).card
  let U:=univ.filter fun o => k≤f o
  have h₁:U.card * k ≤ ∑ o,f o:=by
    calc
      _ = ∑ _o∈U,k:=by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ o∈U,f o:=sum_le_sum (fun _ h' => (mem_filter.mp h').2)
      _≤_:=sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h₂:(∑ o,f o) = ∑ t∈S,(A t).card:=by
    simp only [f,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    rw [← card_filter]
    simp
  apply (Nat.mul_le_mul_right _ h₁).trans
  rw [h₂,sum_mul]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h
variable {F V Y Ω:Type} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
  [AddCommGroup Y] [Module F Y] [Fintype Ω] [DecidableEq Ω]
variable (A:Ω→V →ₗ[F] Y)
def cost (D n:Nat) :=
  ∀ v:V,v≠0→(univ.filter fun o => A o v=0).card * D≤n
def hit (T:Finset F) (f:F→V):Finset Ω :=
  univ.filter fun o => ¬fits f T∧fits (fun i => A o (f i)) T
omit [DecidableEq Ω] [DecidableEq F] in
theorem single (D n:Nat) (hc:cost A D n) (T:Finset F) (ht:1 < T.card)
    (f:F→V):(hit A T f).card * D≤n:=by
  by_cases h:fits f T
  · simp [hit,h]
  obtain ⟨a,ha,b,hb,hn⟩:=one_lt_card.mp ht
  have he : ¬ ∀ i∈T,f i=predict f a b i:=fun hu => h (realize hu)
  push Not at he
  obtain ⟨i,hi,he⟩:=he
  let v:=f i - predict f a b i
  have hv:v≠0:=sub_ne_zero.mpr he
  apply le_trans _ (hc v hv)
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro o ho
  obtain ⟨_,_,x,y,hxy⟩:=mem_filter.mp ho
  have hz:=predict_ok (fun t => A o (f t)) hn x y (hxy a ha) (hxy b hb) i
  have hi':=hxy i hi
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  dsimp only [v]
  rw [map_sub,sub_eq_zero]
  simpa only [predict,pairslope,map_add,map_smul,map_sub] using hi'.trans hz.symm
def extend (T:Finset F) (x : ↥T→V) (i:F) :=
  if hi:i∈T then x ⟨i,hi⟩ else 0
variable (U:F→Finset V)
def some_hit (T:Finset F) :=
  (Fintype.piFinset (fun i : ↥T => U i)).biUnion (fun x => hit A T (extend T x))
theorem triple (D n L:Nat) (hc:cost A D n) (hu : ∀ i,(U i).card≤L)
    (T:Finset F) (ht:T.card=3):(some_hit A U T).card * D≤L^3*n:=by
  apply (Setup.sum_bound _ _ _ n (fun x _ =>
    single A D n hc T (by omega) (extend T x))).trans
  apply Nat.mul_le_mul_right
  rw [Fintype.card_piFinset]
  have he:=prod_le_prod (s:=(univ:Finset ↥T))
    (f:=fun i => (U i.val).card) (g:=fun _ => L) (fun i _ => hu i)
  rwa [prod_const,card_univ,Fintype.card_coe,ht] at he
theorem counted (o:Ω) (S:Finset F) (f:F→V)
    (hf : ∀ i∈S,f i∈U i) (hm:fits (fun i => A o (f i)) S)
    (T:Finset F) (ht:T∈crooked f S):o∈some_hit A U T:=by
  obtain ⟨hs,hn⟩:=mem_filter.mp ht
  have sub:=(mem_powersetCard.mp hs).1
  let x:=fun i : ↥T => f i
  have he : ∀ i∈T,extend T x i=f i:=by
    intro i hi
    simp [extend,x,hi]
  refine mem_biUnion.mpr ⟨x,Fintype.mem_piFinset.mpr
    (fun i => hf _ (sub i.property)),?_⟩
  refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
  · rintro ⟨r,s,ha⟩
    exact hn ⟨r,s,fun i hi => (he i hi).symm.trans (ha i hi)⟩
  · obtain ⟨r,s,ha⟩:=hm
    exact ⟨r,s,fun i hi => (congrArg (A o) (he i hi)).trans (ha i (sub hi))⟩
variable [Fintype F]
def bad (H:Nat) :=
  univ.filter fun o => H.choose 2 ≤
    ((univ:Finset F).powersetCard 3 |>.filter fun T => o∈some_hit A U T).card
theorem bound (D n L H:Nat) (hc:cost A D n) (hu : ∀ i,(U i).card≤L) :
    (bad A U H).card * H.choose 2 * D≤(Fintype.card F).choose 3 * (L^3*n):=by
  have h:=many ((univ:Finset F).powersetCard 3) (some_hit A U) D (L^3*n) (H.choose 2)
    (fun _ ht => triple A U D n L hc hu _ (mem_powersetCard.mp ht).2)
  rw [card_powersetCard,card_univ] at h
  exact h
theorem line {o:Ω} {H:Nat} (ho:o∉bad A U H) (hh:1≤H)
    {S:Finset F} (hs:H < S.card) (f:F→V)
    (hf : ∀ i∈S,f i∈U i) (hm:fits (fun i => A o (f i)) S):fits f S:=by
  by_contra he
  apply ho
  refine mem_filter.mpr ⟨mem_univ _,(Lines.count he hh hs).trans (card_le_card ?_)⟩
  intro T ht
  exact mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp ht).1).2⟩,counted A U o S f hf hm T ht⟩
end
end Quad.Incidence
end SourceQuadIncidence
section SourceQuadAligned
namespace Quad.Aligned
open Finset Lines Fold Gain Claim
noncomputable section
open scoped Classical
variable {F V W I Ω:Type} [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [DecidableEq W] [DecidableEq I] [Fintype Ω] [DecidableEq Ω] {b:Nat}
omit [Fintype F] [DecidableEq F] in
theorem determined {S:Finset F} (hn:1 < S.card) (x y x' y':V)
    (he : ∀ i∈S,x+i • y=x'+i • y') : ∀ i:F,x+i • y=x'+i • y':=by
  obtain ⟨a,ha,c,hc,hn⟩:=one_lt_card.mp hn
  let g:=fun i:F => x+i • y
  intro i
  exact (predict_ok g hn x y rfl rfl i).symm.trans
    (predict_ok g hn x' y' (he a ha) (he c hc) i)
omit [DecidableEq I] in
theorem alignment (A:Ω→V →ₗ[F] (Fin b→F)) (U:F→Finset V)
    (w:Word F V W I) (p:Round F V b) (a d H:Nat) (hh:2≤H)
    (o:Ω) (ho:o∉Incidence.bad A U H)
    (hp : ∀ v i,p.probe i v=A o v i)
    (hu : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    aligned w p a d H:=by
  let S:=scalars w p a d
  intro hc
  change H < S.card at hc
  have h : ∀ i,∃ v,i∈S→possible w p a d i v:=by
    intro i
    by_cases hi:i∈S
    · obtain ⟨v,hv⟩:=(mem_filter.mp hi).2
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun hm => False.elim (hi hm)⟩
  choose f hf using h
  have hline : ∀ g:F→V,(∀ i∈S,possible w p a d i (g i))→fits g S:=by
    intro g hg
    apply Incidence.line A U ho (by omega) hc g (fun i hi => hu i _ (hg i hi).1)
    refine ⟨p.first,p.second,?_⟩
    intro i hi
    funext j
    exact (hp (g i) j).symm.trans ((hg i hi).2 j)
  obtain ⟨x,y,hxy⟩:=hline f hf
  refine ⟨x,y,?_⟩
  intro z u hzu
  have hz:z∈S:=mem_filter.mpr ⟨mem_univ _,u,hzu⟩
  let g:=fun i => if i=z then u else f i
  have hg : ∀ i∈S,possible w p a d i (g i):=by
    intro i hi
    by_cases h:i=z
    · subst i
      simpa [g] using hzu
    simpa [g,h] using hf i hi
  obtain ⟨x',y',he⟩:=hline g hg
  have hst:1 < (S.erase z).card:=by rw [card_erase_of_mem hz]; omega
  have heq : ∀ i∈S.erase z,x'+i • y'=x+i • y:=by
    intro i hi
    obtain ⟨hn,hs⟩:=mem_erase.mp hi
    rw [← he i hs,← hxy i hs]
    simp [g,hn]
  have hx:=determined hst x' y' x y heq z
  simpa [g] using (he z hz).trans hx
end
end Quad.Aligned
end SourceQuadAligned
section SourceQuadSoundFold
namespace Quad.SoundFold
open Finset Probe Fold Gain Claim
noncomputable section
set_option maxHeartbeats 380000
variable {F:Type} [Field F] {m b:Nat}
abbrev Draws (F:Type) (m b:Nat):=Fin b→Point F m
def probes (r:Draws F m b):Table F m →ₗ[F] (Fin b→F) where
  toFun v i:=MvPolynomial.eval (r i) (poly v)
  map_add' u v:=by
    funext i
    simp only [poly,Pi.add_apply,map_sum,map_mul,MvPolynomial.eval_C,add_mul,sum_add_distrib]
  map_smul' a v:=by
    funext i
    simp only [poly,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,MvPolynomial.eval_C,
      mul_assoc,mul_sum,RingHom.id_apply]
variable [DecidableEq F] [Fintype F]
theorem cost (m b:Nat) :
    Incidence.cost (probes (F:=F) (m:=m) (b:=b))
      (Fintype.card F ^ b) (m^b * Fintype.card (Draws F m b)):=by
  intro v hv
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card (t :=
    Fintype.piFinset (fun _:Fin b => zeros v)) ?_)) ?_
  · intro r hr
    apply Fintype.mem_piFinset.mpr
    intro i
    simp only [mem_filter] at hr
    exact mem_filter.mpr ⟨mem_univ _,congrFun hr.2 i⟩
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
  simp only [Draws,Point,Fintype.card_fun,Fintype.card_fin]
  rw [← mul_pow,← mul_pow]
  exact Nat.pow_le_pow_left (zero_count hv) b
variable {I W:Type} [DecidableEq I] [AddCommGroup W] [Module F W] [DecidableEq W]
theorem generic {V Ω:Type} [AddCommGroup V] [Module F V] [Fintype Ω] [DecidableEq Ω]
    (w:Word F V W I)
    (a d H L b:Nat) (hh:2≤H) (hlim:limit w.sites.card a d≤H)
    (A:Ω→V →ₗ[F] (Fin b→F)) (D N:Nat) (hc:Incidence.cost A D N)
    (U:F→Finset V) (hu : ∀ z,(U z).card≤L)
    (hall : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    ∃ E:Finset Ω,
      E.card * H.choose 2 * D ≤
        (Fintype.card F).choose 3 * (L^3 * N) ∧
    ∀ r∉E,∀ p:Round F V b,
      (∀ v i,p.probe i v=A r v i) →
      ∃ S:Finset F,S.card≤H+2 ∧ ∀ z∉S,
        ∃ B:Finset F,B.card≤L*b ∧ ∀ beta∉B,∀ u,
          a+d≤(child w z u).card→ outgoing p z beta u→predecessor w p a d z u:=by
  refine ⟨_,Incidence.bound A U D N L H hc hu,?_⟩
  intro r hr p hp
  have hline:=Aligned.alignment A U w p a d H hh r hr hp hall
  exact one_fold w p a d H L (by omega) hlim hline U hu hall
theorem recover (w:Word F (Table F m) W I)
    (a d H L b:Nat) (hh:2≤H) (hlim:limit w.sites.card a d≤H)
    (U:F→Finset (Table F m)) (hu : ∀ z,(U z).card≤L)
    (hall : ∀ z u,a+d≤(child w z u).card→u∈U z) :
    ∃ E:Finset (Draws F m b),
      E.card * H.choose 2 * Fintype.card F^b ≤
        (Fintype.card F).choose 3 * (L^3 * (m^b * Fintype.card (Draws F m b))) ∧
    ∀ r∉E,∀ p:Round F (Table F m) b,
      (∀ v i,p.probe i v=MvPolynomial.eval (r i) (poly v)) →
      ∃ S:Finset F,S.card≤H+2 ∧ ∀ z∉S,
        ∃ B:Finset F,B.card≤L*b ∧ ∀ beta∉B,∀ u,
          a+d≤(child w z u).card→ outgoing p z beta u→predecessor w p a d z u :=
  generic w a d H L b hh hlim (probes (F:=F) (m:=m) (b:=b))
    (Fintype.card F^b) (m^b * Fintype.card (Draws F m b)) (cost m b) U hu hall
end
end Quad.SoundFold
end SourceQuadSoundFold
section SourceQuadDecode
namespace Quad.Decode
open Finset ProjectedRecovery
variable {I G M S:Type} [DecidableEq G]
theorem firstResult (xs:List I) (f:I→Option M) (truth:M)
    (ok : ∀ i∈xs,∀ y,f i=some y→y=truth)
    (hit : ∃ i∈xs,∃ y,f i=some y) :
    xs.findSome? f=some truth:=by
  induction xs with
  | nil => simp at hit
  | cons i is ih =>
    rw [List.findSome?_cons]
    cases h:f i with
    | some y => rw [ok i (by simp) y h]
    | none =>
      apply ih (fun j hj => ok j (by simp [hj]))
      obtain ⟨j,hj,y,hy⟩:=hit
      have hn:j≠i:=by rintro rfl; simp [h] at hy
      exact ⟨j,(List.mem_cons.mp hj).resolve_left hn,y,hy⟩
def Fits (enc:M→G × Nat→S) (received:G × Nat→S)
    (groups:Finset G) (m:Nat) (x:M):Prop :=
  ∀ j∈rows groups m,enc x j=received j
structure Instance (enc:M→G × Nat→S) (received:G × Nat→S)
    (select:I→Finset G) (solve:I→Option M)
    (m z d:Nat) (truth:M) (bad:Finset (G × Nat)):Prop where
  distance : ∀ x y (s:Finset (G × Nat)),(∀ i∈s,i.2 < m)→z < s.card →
    (∀ i∈s,enc x i=enc y i)→x=y
  valid : ∀ i∉bad,i.2 < m→ received i=enc truth i
  few:bad.card≤d
  sound : ∀ i y,solve i=some y→Fits enc received (select i) m y
  complete : ∀ i,Fits enc received (select i) m truth → ∃ y,solve i=some y
theorem recover {enc:M→G × Nat→S} {received:G × Nat→S}
    {select:I→Finset G} {solve:I→Option M} {m z d:Nat}
    {truth:M} {bad:Finset (G × Nat)}
    (h:Instance enc received select solve m z d truth bad) (ids:List I)
    (enough : ∀ i∈ids,z + d < (select i).card * m)
    (covering : ∀ damaged:Finset G,damaged.card≤d →
      ∃ i∈ids,Disjoint (select i) damaged) :
    ids.findSome? solve=some truth:=by
  apply firstResult
  · intro i hi y hy
    exact consistent_unique enc received truth y z m h.distance bad h.valid
      (select i) (lt_of_le_of_lt (Nat.add_le_add_left h.few z) (enough i hi))
      (h.sound i y hy)
  · obtain ⟨i,hi,hfree⟩:=covering (bad.image Prod.fst) (card_image_le.trans h.few)
    refine ⟨i,hi,h.complete i ?_⟩
    rintro ⟨g,j⟩ hj
    obtain ⟨hmem,hj'⟩:=(in_rows g j _ _).mp hj
    exact (h.valid (g,j) (fun he =>
      disjoint_left.mp hfree hmem (mem_image_of_mem Prod.fst he)) hj').symm
def ids (n:Nat):List (Fin (n+1)):=(List.finRange n).map Fin.succ
theorem idsLength (n:Nat):(ids n).length=n:=by simp [ids]
theorem active {n:Nat} {i:Fin (n+1)}:i∈ids n↔i≠0:=by
  cases i using Fin.cases with
  | zero => simp [ids]
  | succ j => simp [ids]
theorem middle {enc:M→Fin 31 × Nat→S} {received:Fin 31 × Nat→S}
    {solve:Fin 32→Option M} {truth:M} {bad:Finset (Fin 31 × Nat)}
    (h:Instance enc received ProjectedFive.selected solve 324 5171 4 truth bad) :
    (ids 31).findSome? solve=some truth:=by
  apply recover h
  · intro i hi
    rw [ProjectedFive.sixteen i (active.mp hi)]
    decide
  · intro damaged hd
    obtain ⟨i,hi,_,hc⟩:=ProjectedFive.four_cover damaged hd
    exact ⟨i,active.mpr hi,hc⟩
theorem last {enc:M→Fin 63 × Nat→S} {received:Fin 63 × Nat→S}
    {solve:Fin 64→Option M} {truth:M} {bad:Finset (Fin 63 × Nat)}
    (h:Instance enc received ProjectedSix.selected solve 11 338 5 truth bad) :
    (ids 63).findSome? solve=some truth:=by
  apply recover h
  · intro i hi
    rw [ProjectedSix.thirty_two i (active.mp hi)]
    decide
  · intro damaged hd
    obtain ⟨i,hi,_,hc⟩:=ProjectedSix.five_cover damaged hd
    exact ⟨i,active.mpr hi,hc⟩
theorem estimatedFuel (t:Nat) :
    280724117185174 + 1324 * t≤RecursionFast.extractorBudget t:=by
  unfold RecursionFast.extractorBudget
  omega
end Quad.Decode
end SourceQuadDecode
end

-- QuadTaskLocationScalar.lean
section
section SourceQuadEliminate
namespace Quad.Eliminate
variable {F:Type} [Field F] {n:Nat}
abbrev Vec (F:Type) (n:Nat):=Fin n→F
def dot:{n:Nat}→Vec F n→Vec F n→F
  | 0,_,_ => 0
  | _+1,a,x => a 0 * x 0 + dot (fun i => a i.succ) (fun i => x i.succ)
structure Row (F:Type) (n:Nat) where
  a:Vec F n
  b:F
def holds (r:Row F n) (x:Vec F n):Prop:=dot r.a x=r.b
def solves (rs:List (Row F n)) (x:Vec F n):Prop := ∀ r∈rs,holds r x
def tail (a:Vec F (n+1)):Vec F n:=fun i => a i.succ
def substitute (p r:Row F (n+1)):Row F n :=
  let c:=r.a 0 / p.a 0
  ⟨fun i => r.a i.succ - c * p.a i.succ,r.b - c * p.b⟩
def back (p:Row F (n+1)) (x:Vec F n):Vec F (n+1) :=
  Fin.cases ((p.b - dot (tail p.a) x) / p.a 0) x
def free (F:Type) [Field F] (n:Nat):Row F (n+1) :=
  ⟨Fin.cases 1 (fun _ => 0),0⟩
theorem dotSub (a b x:Vec F n) (c:F) :
    dot (fun i => a i - c * b i) x=dot a x - c * dot b x:=by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)]
    ring
theorem backHolds (p:Row F (n+1)) (hp:p.a 0≠0) (x:Vec F n) :
    holds p (back p x):=by
  simp [holds,back,dot,mul_div_cancel₀ _ hp]
  exact sub_add_cancel _ _
theorem residual (p r:Row F (n+1)) (hp:p.a 0≠0) (x:Vec F (n+1))
    (h:holds p x∨r.a 0=0) :
    holds (substitute p r) (tail x)↔holds r x:=by
  let c:=r.a 0 / p.a 0
  have e:c * p.b=r.a 0 * x 0 + c * dot (tail p.a) (tail x):=by
    rcases h with h | h
    · change p.a 0 * x 0 + dot (tail p.a) (tail x)=p.b at h
      rw [← h,mul_add,← mul_assoc]
      simp only [c,div_mul_cancel₀ _ hp]
    · simp [c,h]
  change dot (fun i => tail r.a i - c * tail p.a i) (tail x)=r.b - c * p.b ↔
    r.a 0 * x 0 + dot (tail r.a) (tail x)=r.b
  rw [dotSub,e,← sub_sub,sub_left_inj,eq_sub_iff_add_eq,add_comm]
variable [DecidableEq F]
def pivot (rs:List (Row F (n+1))):Row F (n+1) :=
  (rs.find? fun r => decide (r.a 0≠0)).getD (free F n)
theorem pivotInfo (rs:List (Row F (n+1))) :
    (pivot rs).a 0≠0∧(pivot rs∈rs ∨ ∀ r∈rs,r.a 0=0):=by
  unfold pivot
  cases h:rs.find? (fun r => decide (r.a 0≠0)) with
  | some p =>
    have he:=List.find?_some h
    exact ⟨of_decide_eq_true he,.inl (List.mem_of_find?_eq_some h)⟩
  | none =>
    refine ⟨by simp [free],.inr ?_⟩
    simpa using List.find?_eq_none.mp h
def solve:{n:Nat}→List (Row F n)→Option (Vec F n)
  | 0,rs => if rs.all (fun r => decide (r.b=0)) then some (fun _ => 0) else none
  | _+1,rs =>
    let p:=pivot rs
    (solve (rs.map (substitute p))).map (back p)
theorem correct (rs:List (Row F n)) :
    match solve rs with
    | some y => solves rs y
    | none => ∀ y,¬ solves rs y:=by
  induction n with
  | zero =>
    rw [solve]
    by_cases h:(rs.all fun r => decide (r.b=0))=true
    · rw [if_pos h]
      intro r hr
      have hz:r.b=0:=of_decide_eq_true (List.all_eq_true.mp h r hr)
      exact hz.symm
    · rw [if_neg h]
      intro x hx
      apply h
      exact List.all_eq_true.mpr fun r hr => decide_eq_true (Eq.symm (hx r hr))
  | succ n ih =>
    obtain ⟨hn,hp⟩:=pivotInfo rs
    have recResult:=ih (rs.map (substitute (pivot rs)))
    rw [solve]
    cases he:solve (rs.map (substitute (pivot rs))) with
    | some y =>
      rw [he] at recResult
      intro r hr
      have hy:=recResult _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
      have hb:=backHolds (pivot rs) hn y
      exact (residual (pivot rs) r hn (back (pivot rs) y) (.inl hb)).mp
        (by rw [show tail (back (pivot rs) y)=y by funext i; simp [tail,back]]; exact hy)
    | none =>
      rw [he] at recResult
      intro x hx
      apply recResult (tail x)
      intro s hs
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hs
      exact (residual (pivot rs) r hn x (hp.imp (fun h => hx _ h) (fun h => h r hr))).mpr
        (hx r hr)
end Quad.Eliminate
end SourceQuadEliminate
section SourceQuadRecovery
namespace Quad.Recovery
open Eliminate Decode ProjectedRecovery
variable {g k:Nat} {F I:Type} [Field F] [DecidableEq F]
abbrev Site (g:Nat):=Fin g × Nat
def code (a:Site g→Vec F k) (x:Vec F k) (i:Site g):F:=dot (a i) x
def sites (groups:Finset (Fin g)) (m:Nat):List (Site g) :=
  ((List.finRange g).filter (fun i => decide (i∈groups))).flatMap
    fun i => (List.range m).map (fun j => (i,j))
theorem sitesEq (groups:Finset (Fin g)) (m:Nat) (j:Site g) :
    j∈sites groups m↔j∈rows groups m:=by
  obtain ⟨i,t⟩:=j
  simp [sites,List.mem_finRange,in_rows]
def system (a:Site g→Vec F k) (y:Site g→F) (m:Nat)
    (groups:Finset (Fin g)):List (Row F k) :=
  (sites groups m).map fun j => ⟨a j,y j⟩
omit [DecidableEq F] in
theorem systemIff (a:Site g→Vec F k) (y:Site g→F) (m:Nat)
    (groups:Finset (Fin g)) (x:Vec F k) :
    solves (system a y m groups) x↔Fits (code a) y groups m x:=by
  constructor
  · intro h j hj
    exact h _ (List.mem_map.mpr ⟨j,(sitesEq groups m j).mpr hj,rfl⟩)
  · intro h r hr
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
    exact h j ((sitesEq groups m j).mp hj)
def runTrial (a:Site g→Vec F k) (y:Site g→F) (m:Nat)
    (sel:I→Finset (Fin g)) (i:I):=solve (system a y m (sel i))
structure Conditions (a:Site g→Vec F k) (y:Site g→F)
    (truth:Vec F k) (bad:Finset (Site g)) (m z d:Nat):Prop where
  distance : ∀ x x' (s:Finset (Site g)),(∀ i∈s,i.2 < m)→z < s.card →
    (∀ i∈s,code a x i=code a x' i)→x=x'
  valid : ∀ i∉bad,i.2 < m→y i=code a truth i
  few:bad.card≤d
theorem instantiate {a:Site g→Vec F k} {y:Site g→F} {m z d:Nat}
    {truth:Vec F k} {bad:Finset (Site g)}
    (h:Conditions a y truth bad m z d) (sel:I→Finset (Fin g)) :
    Instance (code a) y sel (runTrial a y m sel) m z d truth bad:=by
  refine ⟨h.distance,h.valid,h.few,?_,?_⟩
  · intro i x hx
    have he:=correct (system a y m (sel i))
    unfold runTrial at hx
    rw [hx] at he
    exact (systemIff _ _ _ _ _).mp he
  · intro i hx
    have he:=correct (system a y m (sel i))
    unfold runTrial
    cases hsolve:solve (system a y m (sel i)) with
    | some x => exact ⟨x,rfl⟩
    | none =>
      rw [hsolve] at he
      exact False.elim (he truth ((systemIff _ _ _ _ _).mpr hx))
theorem recoverMiddle {a:Site 31→Vec F k} {y:Site 31→F}
    {truth:Vec F k} {bad:Finset (Site 31)}
    (h:Conditions a y truth bad 324 5171 4) :
    (ids 31).findSome? (runTrial a y 324 ProjectedFive.selected)=some truth :=
  middle (instantiate h _)
theorem recoverLast {a:Site 63→Vec F k} {y:Site 63→F}
    {truth:Vec F k} {bad:Finset (Site 63)}
    (h:Conditions a y truth bad 11 338 5) :
    (ids 63).findSome? (runTrial a y 11 ProjectedSix.selected)=some truth :=
  last (instantiate h _)
end Quad.Recovery
end SourceQuadRecovery
section SourceQuadTasks
namespace Quad.Tasks
open RecursionFast Quad.Pending Quad.Draw
open scoped NNReal
open scoped Classical
noncomputable section
def agree:Stage→Nat
  | .first => 134350 | .middle => 12905 | .last => 1052
def limit:Stage→Nat
  | .first => 940 | .middle => 3367 | .last => 6159
def zeroCap:Stage→Nat
  | .first => 84121 | .middle => 5171 | .last => 338
structure Layer (j:Stage) where
  Key:Type
  keys:Fintype Key
  address:Key ↪ ByteArray
  Message:Type
  Symbol:Type
  enc:(Key→Digest)→Message→Fin j.rows→Symbol
attribute [instance] Layer.keys
variable {j:Stage}
abbrev Tape (c:Layer j):=c.Key→Digest
def agreements (c:Layer j) (t:Tape c) (x:c.Message) (y:Fin j.rows→c.Symbol) :=
  (Finset.univ.filter fun i => c.enc t x i=y i).card
def good (c:Layer j) (t:Tape c):Prop :=
  (∀ y:Fin j.rows→c.Symbol,∀ f:Fin (limit j + 1)→c.Message,
    Function.Injective f → ¬ ∀ i,agree j≤agreements c t (f i) y) ∧
  ∀ x x':c.Message,x≠x'→agreements c t x (c.enc t x')≤zeroCap j
def Bound (c:Layer j):Prop :=
  (Finset.univ.filter fun t:Tape c => ¬ good c t).card * 2^160≤Fintype.card (Tape c)
def consistent (c:Layer j) (L:Log) (t:Tape c):Prop :=
  ∀ i a,Pending.lookup L (c.address i)=some (c.address i,a)→t i=a
def ready (c:Layer j) (L:Log):Prop := ∃ t,consistent c L t∧good c t
def charge:ℝ≥0:=1 / 2^160
structure Meter (c:Layer j) where
  value:Log→ℝ≥0
  empty:value []=0
  step : ∀ L q,L.length < logCap→value L < 1→q∉L.map Prod.fst →
    (∑ a:Digest,value (L ++ [(q,a)]))≤(value L + charge) * Q
  sound : ∀ L,L.length≤logCap→value L < 1→ ready c L
def Transfer:Prop := ∀ (s:Stage) (c:Layer s),Bound c→Nonempty (Meter c)
structure Runtime where
  State:Type
  parts:Bridge.Components State
  decode:Digest→Proof→Log→Option Wit
  program:XProg
def Runtime.core (r:Runtime):=Bridge.core r.parts r.decode r.program
structure Analysis where
  layer:(s:Stage)→Layer s
  rows:Digest→Select
  mark:Digest→Marks.Mark
  other:Digest→Log→ℝ≥0
def Outer (a:Analysis):=Bound (a.layer .first)
def Inner (a:Analysis) := ∀ s,s ≠ .first→Bound (a.layer s)
def ValidSetup (a:Analysis) (L:Log) := ∀ s,ready (a.layer s) L
def GoodLog (a:Analysis) (vk:Digest) (L:Log) :=
  L.length≤logCap∧a.other vk L < 1∧ValidSetup a L ∧
  (Marks.scan (a.mark vk) [] L).length≤1∧Bridge.reads (a.rows vk) L
def MarkBound (a:Analysis):Prop :=
  ∀ vk L q,L.length < logCap→a.other vk L < 1→ValidSetup a L →
    q∉L.map Prod.fst →
    (∑ d:Digest,bit (a.mark vk L q d))≤Marks.rate * Q
def Payments (a:Analysis):Prop :=
  (∀ vk,a.other vk []=0) ∧
  ∀ vk L q,L.length < logCap→a.other vk L < 1→ValidSetup a L →
    q∉L.map Prod.fst →
    (∑ d:Digest,a.other vk (L ++ [(q,d)])) +
      (reserve Query.addresses (a.rows vk) L q + Marks.fee + 3*charge)*Q ≤
      (a.other vk L + errorCap)*Q
def Extracts (r:Runtime) (vk x:Digest) (π:Proof) (L:Log) :=
  ∃ w,r.decode x π L=some w∧Rel ((candidate r.core).acc vk) x w
def Ordinary (r:Runtime) (a:Analysis):Prop :=
  ∀ vk L x π,GoodLog a vk L→Lvm.T.isS π=true→Bridge.projected π=false →
    (r.parts.ordinary vk x π).runLog L=some true→Extracts r vk x π L
def Projected (r:Runtime) (a:Analysis):Prop :=
  ∀ vk L x π,GoodLog a vk L→Lvm.T.isS π=true→Bridge.projected π=true →
    ∀ f suffix prev state d,Front.decode π=some (f,suffix) →
    (r.parts.front vk x f).runLog L=some (some (prev,state)) →
    Pending.lookup L (Front.bindInput prev f)=some (Front.bindInput prev f,d) →
    (r.parts.opening state d suffix).runLog L=some true→Extracts r vk x π L
def Runs (r:Runtime):=Computes r.program (Quad.extract r.core) extractorBudget
def Size (r:Runtime):=r.program.body.size≤progCap
end
end Quad.Tasks
end SourceQuadTasks
section SourceQuadTaskTransfer
namespace Quad.Tasks
open RecursionFast Quad.Pending Quad.Draw
open scoped NNReal
open scoped Classical
noncomputable section
namespace Joint
variable {ι:Type} (addresses:ι ↪ ByteArray)
def fill (L:Log) (t:(ι→Digest)):(ι→Digest) :=
  fun i => ((lookup L (addresses i)).map Prod.snd).getD (t i)
theorem fill_hit [DecidableEq ι] (L:Log) (t:(ι→Digest)) (i:ι) (a:Digest) :
    fill addresses (L ++ [(addresses i,a)]) t=fill addresses L (Function.update t i a):=by
  funext k
  by_cases h:k=i
  · subst k
    unfold fill lookup
    rw [List.find?_append]
    cases L.find? (fun z => decide (z.1=addresses i)) <;> simp
  · simp [fill,lookup,List.find?_append,Ne.symm h,Function.update_of_ne h]
theorem fill_miss (L:Log) (t:(ι→Digest)) (q:ByteArray) (a:Digest)
    (h : ¬ ∃ i,q=addresses i):fill addresses (L ++ [(q,a)]) t=fill addresses L t:=by
  funext i
  have hi:q≠addresses i:=fun he => h ⟨i,he⟩
  simp [fill,lookup,List.find?_append,hi]
def exchange [DecidableEq ι] (i:ι):Equiv.Perm (Digest × (ι→Digest)) where
  toFun p:=(p.2 i,Function.update p.2 i p.1)
  invFun p:=(p.2 i,Function.update p.2 i p.1)
  left_inv p:=by simp [Function.update_idem]
  right_inv p:=by simp [Function.update_idem]
theorem draw_sum [Fintype ι] [DecidableEq ι] (L:Log) (q:ByteArray) (f:(ι→Digest)→ℝ≥0) :
    (∑ a:Digest,∑ t:(ι→Digest),f (fill addresses (L ++ [(q,a)]) t)) =
      (∑ t:(ι→Digest),f (fill addresses L t)) * Q:=by
  rw [← const_sum]
  by_cases h : ∃ i,q=addresses i
  · obtain ⟨i,rfl⟩:=h
    have he:=Equiv.sum_comp (exchange i) (fun p => f (fill addresses L p.2))
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
    simp only [fill_hit]
    exact he
  · simp only [fun t a => fill_miss addresses L t q a h]
end Joint
namespace Transfer
variable {s:Stage} (c:Layer s)
abbrev fill:=Joint.fill c.address
theorem fill_consistent (L:Log) (t:Tape c):consistent c L (fill c L t):=by
  intro i a ha
  simp [fill,Joint.fill,ha]
def mass (L:Log):ℝ≥0 :=
  (∑ t:Tape c,if ¬ good c (fill c L t) then (1:ℝ≥0) else 0) / Fintype.card (Tape c)
theorem count_pos:(0:ℝ≥0) < Fintype.card (Tape c):=by
  exact_mod_cast Fintype.card_pos (α:=Tape c)
theorem mass_empty (hb:Bound c):mass c []≤charge:=by
  have he : ∀ t:Tape c,fill c [] t=t:=fun _ => rfl
  simp only [mass,he,Finset.sum_boole,charge]
  rw [div_le_div_iff₀ (count_pos c) (by positivity),one_mul]
  unfold Bound at hb
  exact_mod_cast hb
theorem mass_step (L:Log) (q:ByteArray) :
    (∑ a:Digest,mass c (L ++ [(q,a)]))=mass c L * Q:=by
  unfold mass
  rw [← Finset.sum_div,Joint.draw_sum c.address L q (fun u => if ¬ good c u then 1 else 0),div_mul_eq_mul_div]
theorem mass_sound (L:Log) (h:mass c L < 1):ready c L:=by
  by_contra hn
  have bad : ∀ t:Tape c,¬ good c (fill c L t) :=
    fun t hg => hn ⟨_,fill_consistent c L t,hg⟩
  simp [mass,bad] at h
def meter (hb:Bound c):Meter c where
  value L:=if L=[] then 0 else mass c L
  empty:=rfl
  step L q _ _ _:=by
    simp only [List.append_eq_nil_iff,List.cons_ne_nil,and_false,ite_false,mass_step]
    apply mul_le_mul_of_nonneg_right _ qpos.le
    split
    · subst L
      rw [zero_add]
      exact mass_empty c hb
    · exact le_self_add
  sound L _ h:=by
    apply mass_sound
    split at h
    · subst L
      exact lt_of_le_of_lt (mass_empty c hb) (by norm_num [charge])
    · exact h
end Transfer
theorem transfer:Transfer:=fun _ c hb => ⟨Transfer.meter c hb⟩
end
end Quad.Tasks
end SourceQuadTaskTransfer
section SourceQuadTaskPayEvents
namespace Quad.Tasks.Pay
open RecursionFast Pending Finset
open scoped NNReal Classical
noncomputable section
def Drift (cost:Log→ℝ≥0) (L:Log) (q:ByteArray) (ε:ℝ≥0) :=
  (∑ d:Digest,cost (L ++ [(q,d)]))≤(cost L + ε) * Q
theorem Drift.add {f g:Log→ℝ≥0} {L:Log} {q:ByteArray} {ε δ:ℝ≥0}
    (hf:Drift f L q ε) (hg:Drift g L q δ) :
    Drift (fun P => f P + g P) L q (ε+δ):=by
  unfold Drift at *
  rw [sum_add_distrib]
  apply (add_le_add hf hg).trans_eq
  rw [← add_mul,add_add_add_comm]
abbrev Event:=Log→ByteArray→Finset Digest
def issued (f:Event):Issue :=
  fun L q d => ⟨decide (d∈f L q),[],List.nodup_nil⟩
def tally (f:Event):=potential (issued f)
theorem tally_empty (f:Event):tally f []=0:=rfl
theorem tally_step (f:Event) (L:Log) (q:ByteArray) (ε:ℝ≥0)
    (hc:((f L q).card:ℝ≥0)≤ε * Q):Drift (tally f) L q ε:=by
  apply potential_step
  simpa only [risk,issued,joint,mul_one,bit,decide_eq_true_eq,sum_boole,
    filter_mem_eq_inter,univ_inter]
theorem excluded (f:Event) {P S:Log} {q:ByteArray} {d:Digest}
    (h:tally f (P ++ (q,d) :: S) < 1):d∉f P q:=by
  have mem:issued f P q d∈tickets (issued f) [] (P ++ (q,d) :: S):=by
    clear h
    induction S using List.reverseRec with
    | nil => simp [tickets_append]
    | append_singleton t e ih =>
      obtain ⟨k,a⟩:=e
      rw [← List.cons_append,← List.append_assoc,tickets_append]
      exact List.mem_append_left _ ih
  intro hd
  exact no_realized (issued f) _ h _ mem ⟨decide_eq_true hd,by simp [issued]⟩
def slice (q:ByteArray) (i:Nat):Digest :=
  Vector.ofFn fun j => q.data.toList[i+j.val]?.getD 0
theorem slice_of_parts {q:ByteArray} {p s:List UInt8} {d:Digest}
    (h:q.data.toList=p ++ d.toList ++ s):slice q p.length=d:=by
  ext i hi
  simp only [slice,Vector.getElem_ofFn,h,List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right p.length i),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hi:i < d.toList.length)]
  simp [hi]
def digestOffsets:Finset Nat:={0,48,80,720,1544}
def windows (q:ByteArray):Finset Digest :=
  if q.size≤queryCap then digestOffsets.image (slice q) else ∅
theorem windows_le (q:ByteArray):(windows q).card≤5:=by
  unfold windows
  split
  · exact card_image_le.trans (by decide:digestOffsets.card≤5)
  · simp
theorem window_mem (q:ByteArray) (hc:q.size≤queryCap) {p s:List UInt8}
    {d:Digest} (h:q.data.toList=p ++ d.toList ++ s)
    (hoff:p.length∈digestOffsets):d∈windows q:=by
  rw [windows,ite_eq_left hc]
  exact mem_image.mpr ⟨p.length,hoff,slice_of_parts h⟩
def full:Event:=fun L q =>
  (L.map Prod.snd).toFinset ∪
    (insert q (L.map Prod.fst).toFinset).biUnion windows
theorem full_card (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    (full L q).card≤2^120 + 5*2^120:=by
  let keys:=insert q (L.map Prod.fst).toFinset
  have hk:keys.card≤logCap :=
    (card_insert_le _ _).trans ((Nat.add_le_add_right (List.toFinset_card_le _) 1).trans
      (by simpa using hl))
  have ha:(L.map Prod.snd).toFinset.card≤logCap :=
    (List.toFinset_card_le _).trans (by simpa using hl.le)
  refine (card_union_le _ _).trans (Nat.add_le_add ha (card_biUnion_le.trans ?_))
  apply (sum_le_card_nsmul keys _ 5 (fun k _ => windows_le k)).trans
  exact (Nat.mul_le_mul_right 5 hk).trans (by decide)
def projectedFullRate:ℝ≥0:=(2^120 + 5*2^120) / Q
def ordinaryFullRate:ℝ≥0:=(3*2^120) / Q
def fullRate:ℝ≥0:=projectedFullRate + ordinaryFullRate
theorem projected_full_step (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    Drift (tally full) L q projectedFullRate:=by
  apply tally_step
  rw [projectedFullRate,div_mul_cancel₀ _ qpos.ne']
  exact_mod_cast full_card L q hl
theorem full_step (L:Log) (q:ByteArray) (hl:L.length < logCap) :
    Drift (tally full) L q fullRate:=by
  apply tally_step
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_self_add:projectedFullRate≤fullRate) zero_le)
  rw [projectedFullRate,div_mul_cancel₀ _ qpos.ne']
  exact_mod_cast full_card L q hl
theorem fresh_answer {P S:Log} {q:ByteArray} {d:Digest}
    (h:tally full (P ++ (q,d) :: S) < 1):d∉P.map Prod.snd :=
  fun hm => excluded full h (mem_union_left _ (List.mem_toFinset.mpr hm))
theorem no_window {P S:Log} {q k:ByteArray} {d:Digest}
    (h:tally full (P ++ (q,d) :: S) < 1) (hk:k=q∨k∈P.map Prod.fst)
    (hc:k.size≤queryCap) (p s:List UInt8) (hoff:p.length∈digestOffsets) :
    k.data.toList≠p ++ d.toList ++ s:=by
  intro he
  exact excluded full h (mem_union_right _ (mem_biUnion.mpr
    ⟨k,mem_insert.mpr (hk.imp_right List.mem_toFinset.mpr),window_mem k hc he hoff⟩))
end
end Quad.Tasks.Pay
end SourceQuadTaskPayEvents
section SourceQuadTaskPayAuth
namespace Quad.Tasks.Pay
open RecursionFast Pending Finset
open scoped NNReal Classical
noncomputable section
structure Location where
  level:Nat
  depth:Nat
  pos:Nat
  deriving DecidableEq
namespace Location
variable (z:Location)
def height:=if z.level=2 then 20 else 21
def Valid:Prop:=z.level < 3∧z.depth≤z.height∧z.pos < 2^z.depth
def wideDepth:=if z.level=0 then 11 else if z.level=1 then 13 else 16
def Wide:Prop:=0 < z.depth∧z.depth≤z.wideDepth
def parent:Location:=⟨z.level,z.depth - 1,z.pos / 2⟩
theorem parent_ne (h:z.Wide):z.parent≠z:=by
  intro he
  have hd:=congrArg Location.depth he
  have:=h.1
  simp only [parent] at hd
  omega
def header :=
  (if z.depth=z.height then 0x6c65616600000000 else 0x6e6f646500000000)
    + z.level * 2^29 + z.depth * 2^23 + z.pos
def bytes:=if z.depth=z.height then (if z.level=0 then 337 else 289) else 73
def domain:UInt8:=if z.depth=z.height then 0x44 else 0x45
def unpack (w:Nat):Location :=
  ⟨w / 2^29 % 8,w / 2^23 % 64,w % 2^23⟩
theorem unpack_header (hv:z.Valid) :
    z.header < 2^64∧unpack z.header=z:=by
  obtain ⟨hl,hd,hp⟩:=hv
  have hd':z.depth≤21:=hd.trans (by unfold height; split <;> decide)
  have hp':=hp.trans_le (Nat.pow_le_pow_right (by decide:0 < 2) hd')
  cases z
  simp only [unpack,header,Location.mk.injEq] at *
  split <;> omega
def request (body:List UInt8):ByteArray :=
  ⟨(enc64 z.header ++ body ++ [z.domain]).toArray⟩
end Location
def parse (q:ByteArray):Option Location :=
  let w:=ofLE (q.data.toList.take 8)
  let z:=Location.unpack w
  if z.Valid∧w=z.header∧q.size=z.bytes∧q.data.toList.getLast? = some z.domain then
    some z
  else none
theorem parse_request {z:Location} (hv:z.Valid) (body:List UInt8)
    (hb:8 + body.length + 1=z.bytes):parse (z.request body)=some z:=by
  obtain ⟨hw,hz⟩:=z.unpack_header hv
  have ht:((enc64 z.header ++ body ++ [z.domain]).take 8)=enc64 z.header:=by
    rw [List.append_assoc,← enc64_length z.header,List.take_left]
  have hs:(z.request body).size=z.bytes:=by
    change (enc64 z.header ++ body ++ [z.domain]).toArray.size=_
    simp [enc64_length,← hb,Nat.add_assoc]
  have hb':(z.request body).data.toList=enc64 z.header ++ body ++ [z.domain]:=by
    simp [Location.request]
  unfold parse
  dsimp only
  rw [hb',ht,ofLE_enc64,Nat.mod_eq_of_lt hw,hz,hs]
  simp [hv]
def Wide (q:ByteArray):Prop := ∃ z,parse q=some z∧z.Wide
def Short (q:ByteArray):Prop :=
  ∃ z,parse q=some z∧z.wideDepth < z.depth
theorem disjoint {q:ByteArray} (hw:Wide q) : ¬ Short q:=by
  obtain ⟨z,hz,h⟩:=hw
  rintro ⟨w,hw,h'⟩
  obtain rfl:=Option.some.inj (hz.symm.trans hw)
  exact h'.not_ge h.2
theorem parse_nonce (seed:Digest) (v:Nat):parse (Nonce.requestKey seed v)=none:=by
  have hs:(Nonce.requestKey seed v).size=41:=by
    change (Nonce.requestKey seed v).data.size=_
    simp [Nonce.requestKey,Query.nonce,Query.request]
  unfold parse
  dsimp only
  split
  · rename_i h
    have:=h.2.2.1
    unfold Location.bytes at this
    split at this
    · split at this <;> omega
    · omega
  · rfl
abbrev Label:=Fin (2^252)
def parts:Digest ≃ Fin (2^4) × Label :=
  word.trans ((finCongr (by decide:2^256=2^4 * 2^252)).trans finProdFinEquiv.symm)
def label (d:Digest):=(parts d).2
theorem low (d:Digest):(label d).val=(word d).val % 2^252:=rfl
def child (z:Location) (q:ByteArray):Label :=
  label (slice q (8 + 32 * (z.pos % 2)))
theorem child_request (z:Location) (a b:Digest) :
    child z (z.parent.request (a.toList ++ b.toList)) =
      label (if z.pos % 2=0 then a else b):=by
  let p:=enc64 z.parent.header
  let s:=[z.parent.domain]
  let k:=z.parent.request (a.toList ++ b.toList)
  have hk:k.data.toList=p ++ a.toList ++ b.toList ++ s:=by
    simp [k,p,s,Location.request,List.append_assoc]
  unfold child
  split
  · rename_i he
    rw [show 8 + 32 * (z.pos % 2)=p.length by simp [p,he,enc64_length]]
    exact congrArg label (slice_of_parts (s:=b.toList ++ s) (by rw [hk,List.append_assoc _ b.toList]))
  · rename_i he
    have he':z.pos % 2=1:=by omega
    rw [show 8 + 32 * (z.pos % 2)=(p ++ a.toList).length by simp [p,he',enc64_length]]
    exact congrArg label (slice_of_parts hk)
def blocked (z:Location) (e:ByteArray × Digest):Option Label :=
  if parse e.1=some z then some (label e.2)
  else if parse e.1=some z.parent then some (child z e.1)
  else none
def forbidden (z:Location) (L:Log):=(L.filterMap (blocked z)).toFinset
theorem forbidden_le (z:Location) (L:Log):(forbidden z L).card≤L.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
theorem answer_mem {z:Location} {L:Log} {k:ByteArray} {a:Digest}
    (hm:(k,a)∈L) (hk:parse k=some z):label a∈forbidden z L :=
  List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hm,by simp [blocked,hk]⟩)
theorem reference_mem {z:Location} {L:Log} {k:ByteArray} {a:Digest}
    (hw:z.Wide) (hm:(k,a)∈L) (hk:parse k=some z.parent) :
    child z k∈forbidden z L :=
  List.mem_toFinset.mpr (List.mem_filterMap.mpr
    ⟨_,hm,by simp [blocked,hk,z.parent_ne hw]⟩)
def auth:Event:=fun L q =>
  match parse q with
  | some z => if z.Wide then univ.filter (fun d => label d∈forbidden z L) else ∅
  | none => ∅
theorem auth_card (S:Finset Label) :
    (univ.filter fun d => label d∈S).card=2^4 * S.card:=by
  let A:=(univ:Finset (Fin (2^4))) ×ˢ S
  have h:(univ.filter fun d => label d∈S)=A.map parts.symm.toEmbedding:=by
    ext d
    rw [mem_filter]
    simp [label,A]
  rw [h,card_map,card_product,card_univ,Fintype.card_fin]
def authRate (i:Nat):ℝ≥0:=(i:ℝ≥0) / 2^252
theorem auth_step (L:Log) (q:ByteArray) :
    Drift (tally auth) L q (if Wide q then authRate L.length else 0):=by
  apply tally_step
  cases hp:parse q with
  | none => simp [auth,hp]
  | some z =>
    by_cases hw:z.Wide
    · rw [ite_eq_left (show Wide q from ⟨z,hp,hw⟩)]
      simp only [auth,hp,ite_eq_left hw,auth_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (forbidden_le z L)) zero_le).trans_eq ?_
      unfold authRate Q
      rw [div_mul_eq_mul_div,eq_div_iff (by positivity)]
      ring
    · simp [auth,hp,hw]
theorem auth_safe {P S:Log} {q:ByteArray} {d:Digest} {z:Location}
    (h:tally auth (P ++ (q,d) :: S) < 1) (hp:parse q=some z) (hw:z.Wide) :
    label d∉forbidden z P:=by
  intro hb
  exact excluded auth h (by simp [auth,hp,hw,hb])
end
end Quad.Tasks.Pay
end SourceQuadTaskPayAuth
section SourceQuadTaskLocationScalar
namespace Quad.Tasks.Pay.ShortProduct
open RecursionFast Pending
open scoped NNReal
noncomputable section
def z (b:Nat):ℝ≥0:=8 * 2^b / 2^240
def Admissible (b:Nat) (a:ℝ≥0):Prop :=
  (5/2≤z b∧a≤(1+5/2)*(1+z b)) ∨
  ∃ t:ℝ≥0,t^2≤5/2*z b∧a≤(1+t)^2
structure Profile where
  width:Location→Nat
  value:Location→ℝ≥0
structure Valid (p:Profile):Prop where
  bits : ∀ l:Location,l.Valid→l.wideDepth < l.depth→p.width l≤252
  lower : ∀ l:Location,l.Valid→l.wideDepth < l.depth→1≤p.value l
  upper : ∀ l:Location,l.Valid→l.wideDepth < l.depth→Admissible (p.width l) (p.value l)
theorem excess {x a:ℝ≥0} {b:Nat} (hx:x≤1) (ha:Admissible b a) :
    x * (a/(1+5/2*x) - 1)≤z b:=by
  rw [mul_tsub,mul_one,tsub_le_iff_right,← mul_div_assoc,div_le_iff₀ (by positivity)]
  rcases ha with ⟨hz,ha⟩ | ⟨t,ht,ha⟩
  · apply (mul_le_mul_of_nonneg_left ha zero_le).trans
    have h:5/2*x≤z b:=(mul_le_of_le_one_right zero_le hx).trans hz
    rw [← NNReal.coe_le_coe] at hx h ⊢
    push_cast at hx h ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  · apply (mul_le_mul_of_nonneg_left ha zero_le).trans
    have hm:=mul_le_mul_of_nonneg_left ht (zero_le:0≤x)
    rw [← NNReal.coe_le_coe] at ht hm ⊢
    push_cast at ht hm ⊢
    linarith only [hm,ht,sq_nonneg (5/2*(x:ℝ) - (t:ℝ))]
end
end Quad.Tasks.Pay.ShortProduct
end SourceQuadTaskLocationScalar
end
