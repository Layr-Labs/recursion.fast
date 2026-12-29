import ProjectedScalar
import ProjectedSupport
import Mathlib.Data.Finset.Sort
namespace ProjectedMiddleRecovery
open Finset
namespace Five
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
end Five
namespace Eliminate
variable {F:Type} [Field F] {n d:ℕ}
abbrev Vec (α:Type) (n:ℕ):=Fin n→α
def cache {α:Type} (f:Vec α n):Vec α n :=
  (Vector.ofFn f).get
@[simp] theorem cache_at {α:Type} (f:Vec α n) (i:Fin n):cache f i=f i:=by
  simp [cache,Vector.get]
  exact congrArg f (Fin.ext rfl)
theorem cache_eq {α:Type} (f:Vec α n):cache f=f:=funext (cache_at f)
def dot:{n:ℕ}→Vec F n→Vec F n→F
  | 0,_,_ => 0
  | _+1,a,x => a 0 * x 0 + dot (fun i => a i.succ) (fun i => x i.succ)
structure Row (F:Type) (d n:ℕ) where
  a:Vec F n
  b:Vec F d
abbrev Block (F:Type) (d n:ℕ):=Vec (Vec F d) n
def holds (r:Row F d n) (x:Block F d n):Prop :=
  ∀ i,dot r.a (fun j => x j i)=r.b i
def solves (rs:List (Row F d n)) (x:Block F d n):Prop := ∀ r∈rs,holds r x
def tail {α:Type} (a:Vec α (n+1)):Vec α n:=fun i => a i.succ
def substitute (p r:Row F d (n+1)):Row F d n :=
  let c:=r.a 0 / p.a 0
  ⟨cache (fun i => r.a i.succ - c * p.a i.succ),cache (fun i => r.b i - c * p.b i)⟩
def back (p:Row F d (n+1)) (x:Block F d n):Block F d (n+1) :=
  Fin.cases (cache (fun i => (p.b i - dot (tail p.a) (fun j => x j i)) / p.a 0)) x
def free (F:Type) [Field F] (d n:ℕ):Row F d (n+1) :=
  ⟨Fin.cases 1 (fun _ => 0),fun _ => 0⟩
theorem dotSub (a b x:Vec F n) (c:F) :
    dot (fun i => a i - c * b i) x=dot a x - c * dot b x:=by
  induction n with
  | zero => simp [dot]
  | succ n ih =>
    simp only [dot]
    rw [ih (fun i => a i.succ) (fun i => b i.succ) (fun i => x i.succ)]
    ring
theorem backHolds (p:Row F d (n+1)) (hp:p.a 0≠0) (x:Block F d n) :
    holds p (back p x):=by
  intro i
  simp [back,dot,mul_div_cancel₀ _ hp]
  exact sub_add_cancel _ _
theorem residual (p r:Row F d (n+1)) (hp:p.a 0≠0) (x:Block F d (n+1))
    (h:holds p x∨r.a 0=0) :
    holds (substitute p r) (tail x)↔holds r x:=by
  unfold holds
  apply forall_congr'
  intro i
  let c:=r.a 0 / p.a 0
  let y:Vec F (n+1):=fun j => x j i
  have e:c * p.b i=r.a 0 * y 0 + c * dot (tail p.a) (tail y):=by
    rcases h with h | h
    · have e':p.a 0 * y 0 + dot (tail p.a) (tail y)=p.b i:=h i
      rw [← e',mul_add,← mul_assoc]
      simp only [c,div_mul_cancel₀ _ hp]
    · simp [c,h]
  simp only [substitute,cache_eq]
  change dot (fun j => tail r.a j - c * tail p.a j) (tail y)=r.b i - c * p.b i ↔
    r.a 0 * y 0 + dot (tail r.a) (tail y)=r.b i
  rw [dotSub,e,← sub_sub,sub_left_inj,eq_sub_iff_add_eq,add_comm]
variable [DecidableEq F]
def pivot (rs:List (Row F d (n+1))):Row F d (n+1) :=
  (rs.find? fun r => decide (r.a 0≠0)).getD (free F d n)
theorem pivotInfo (rs:List (Row F d (n+1))) :
    (pivot rs).a 0≠0∧(pivot rs∈rs ∨ ∀ r∈rs,r.a 0=0):=by
  unfold pivot
  cases h:rs.find? (fun r => decide (r.a 0≠0)) with
  | some p =>
    have he:=List.find?_some h
    exact ⟨of_decide_eq_true he,.inl (List.mem_of_find?_eq_some h)⟩
  | none =>
    refine ⟨by simp [free],.inr ?_⟩
    simpa using List.find?_eq_none.mp h
def solve:{n:ℕ}→List (Row F d n)→Option (Block F d n)
  | 0,rs => if rs.all (fun r => decide (r.b=0)) then some (fun _ => 0) else none
  | _+1,rs =>
    let p:=pivot rs
    (solve (rs.map (substitute p))).map (back p)
theorem correct (rs:List (Row F d n)) :
    match solve rs with
    | some y => solves rs y
    | none => ∀ y,¬ solves rs y:=by
  induction n with
  | zero =>
    rw [solve]
    by_cases h:(rs.all fun r => decide (r.b=0))=true
    · rw [ite_eq_left h]
      intro r hr i
      have hz:r.b=0:=of_decide_eq_true (List.all_eq_true.mp h r hr)
      exact (congrFun hz i).symm
    · rw [ite_eq_right h]
      intro x hx
      apply h
      exact List.all_eq_true.mpr fun r hr => decide_eq_true (funext fun i => Eq.symm (hx r hr i))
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
end Eliminate
open Eliminate Lvm6.ProjectedCode
variable {n k d:ℕ} {F:Type} [Field F]
theorem dot_sum (a x:Vec F k):dot a x = ∑ i,a i * x i:=by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    rw [dot,Fin.sum_univ_succ,ih]
def coeff (r:Rows F n k) (j:Fin n):Vec F k :=
  fun i => r j (Pi.single i 1)
theorem eval_coeff (r:Rows F n k) (j:Fin n) (x:Vec F k) :
    dot (coeff r j) x=r j x:=by
  have h:(∑ i:Fin k,x i • (Pi.single i 1:Fin k→F))=x:=by
    funext a
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [dot_sum,← congrArg (r j) h,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl
abbrev Site:=Fin 31 × Fin 324
def positions (S:Finset (Fin n)) (hS:10044≤S.card):Site→Fin n :=
  let sites:=(S.sort (· ≤ ·)).toArray
  fun z => sites[(finProdFinEquiv z).val]'(by
    rw [show sites.size=S.card by simp [sites]]
    exact lt_of_lt_of_le (finProdFinEquiv z).isLt hS)
theorem positions_eq (S:Finset (Fin n)) (hS:10044≤S.card) (z:Site) :
    positions S hS z=S.orderEmbOfFin rfl ⟨(finProdFinEquiv z).val,
      lt_of_lt_of_le (finProdFinEquiv z).isLt hS⟩:=by
  rw [orderEmbOfFin_apply]
  simp [positions]
theorem retained (S:Finset (Fin n)) (hS:10044≤S.card) (z:Site) :
    positions S hS z∈S:=by rw [positions_eq]; exact S.orderEmbOfFin_mem _ _
theorem distinct (S:Finset (Fin n)) (hS:10044≤S.card) :
    Function.Injective (positions S hS):=by
  intro a b hab
  apply finProdFinEquiv.injective
  apply Fin.ext
  rw [positions_eq,positions_eq] at hab
  exact congrArg (@Fin.val S.card) ((S.orderEmbOfFin rfl).injective hab)
def places (i:Fin 32):Finset Site:=Five.selected i ×ˢ univ
def locations (i:Fin 32):List Site :=
  ((List.finRange 31).filter fun g => (Five.mask i).testBit g.val).flatMap fun g =>
    (List.finRange 324).map (fun u => (g,u))
theorem mem_locations (i:Fin 32) (z:Site) :
    z∈locations i↔z∈places i:=by
  obtain ⟨a,b⟩:=z
  simp [places,locations,List.mem_finRange,Five.selected]
def ids:List (Fin 32):=(List.finRange 31).map Fin.succ
theorem active (i:Fin 32):i∈ids↔i≠0:=by
  cases i using Fin.cases with
  | zero => simp [ids]
  | succ j => simp [ids]
theorem trial_size (i:Fin 32) (hi:i∈ids):(places i).card=5184:=by
  rw [places,card_product,Five.sixteen _ ((active _).mp hi),card_univ,Fintype.card_fin]
theorem cover (bad:Finset Site) (h:bad.card≤4) :
    ∃ i∈ids,Disjoint (places i) bad:=by
  obtain ⟨i,hi,_,hd⟩:=Five.four_cover (bad.image Prod.fst) (card_image_le.trans h)
  exact ⟨i,(active i).mpr hi,disjoint_left.mpr fun j hj hbad =>
    disjoint_left.mp hd (mem_product.mp hj).1 (mem_image_of_mem Prod.fst hbad)⟩
def sheet (a:Fin n→Vec F k) (y:Fin n→Vec F d)
    (S:Finset (Fin n)) (hS:10044≤S.card):Site→Row F d k :=
  let pos:=positions S hS
  let data:=cache fun u:Fin (31*324) =>
    let j:=pos (finProdFinEquiv.symm u)
    ({ a:=cache (a j),b:=cache (y j) }:Row F d k)
  fun z => data (finProdFinEquiv z)
omit [Field F] in
theorem sheet_eq (a:Fin n→Vec F k) (y:Fin n→Vec F d)
    (S:Finset (Fin n)) (hS:10044≤S.card) (z:Site) :
    sheet a y S hS z=⟨a (positions S hS z),y (positions S hS z)⟩:=by
  simp only [sheet,cache_eq,Equiv.symm_apply_apply]
def system (data:Site→Row F d k) (i:Fin 32):=(locations i).map data
theorem fits (data:Site→Row F d k) (i:Fin 32) (x:Block F d k) :
    solves (system data i) x ↔ ∀ z∈places i,holds (data z) x:=by
  constructor
  · intro h z hz
    exact h _ (List.mem_map.mpr ⟨z,(mem_locations i z).mpr hz,rfl⟩)
  · intro h r hr
    obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hr
    exact h z ((mem_locations i z).mp hz)
variable [DecidableEq F]
theorem firstResult {I M:Type} (xs:List I) (f:I→Option M) (truth:M)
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
def recover (a:Fin n→Vec F k) (y:Fin n→Vec F d)
    (S:Finset (Fin n)):Option (Block F d k) :=
  if h:10044≤S.card then
    let data:=sheet a y S h
    ids.findSome? (fun i => solve (system data i))
  else none
theorem recover_ok (r:Rows F n k) {A L:ℕ} (hr:Scalar r A L 5171)
    (y:Fin n→Vec F d) (S G:Finset (Fin n)) (x:Block F d k)
    (hS:10044≤S.card) (hD:(S \ G).card≤4)
    (hG : ∀ j∈G,∀ u,r j (fun i => x i u)=y j u) :
    recover (coeff r) y S=some x:=by
  let pos:=positions S hS
  let data:=sheet (coeff r) y S hS
  let bad:=univ.filter fun z => pos z∉G
  have few:bad.card≤4:=by
    refine le_trans (card_le_card_of_injOn pos ?_ (distinct S hS).injOn) hD
    exact fun z hz => mem_sdiff.mpr ⟨retained S hS z,(mem_filter.mp hz).2⟩
  have good (z:Site) (hz:z∉bad):pos z∈G:=by
    by_contra h
    exact hz (mem_filter.mpr ⟨mem_univ _,h⟩)
  have row (z:Site) (v:Block F d k) :
      holds (data z) v ↔ ∀ u,r (pos z) (fun i => v i u)=y (pos z) u:=by
    simp only [data,sheet_eq,holds,eval_coeff,pos]
  unfold recover
  rw [dite_eq_left hS]
  apply firstResult
  · intro i hi v hv
    have hs:=correct (system data i)
    change solve (system data i)=some v at hv
    rw [hv] at hs
    have fit:=(fits data i v).mp hs
    have large:=le_card_sdiff bad (places i)
    rw [trial_size i hi] at large
    have eq (u:Fin d):(fun j => v j u)=fun j => x j u:=by
      by_contra hn
      have zcap:=hr.zeros _ (sub_ne_zero.mpr hn)
      have hh:(places i \ bad).card≤5171:=by
        refine le_trans (card_le_card_of_injOn pos ?_ (distinct S hS).injOn) zcap
        intro z hz
        obtain ⟨h₁,h₂⟩:=mem_sdiff.mp hz
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rw [map_sub,sub_eq_zero]
        exact ((row z v).mp (fit z h₁) u).trans (hG _ (good z h₂) u).symm
      omega
    exact funext fun a => funext fun u => congrFun (eq u) a
  · obtain ⟨i,hi,hf⟩:=cover bad few
    refine ⟨i,hi,?_⟩
    have hs:=correct (system data i)
    change ∃ v,solve (system data i)=some v
    cases he:solve (system data i) with
    | some v => exact ⟨v,rfl⟩
    | none =>
      rw [he] at hs
      exact False.elim (hs x ((fits data i x).mpr fun z hz =>
        (row z x).mpr (hG _ (good z (disjoint_left.mp hf hz)))))
variable {E:Type} {s:ℕ}
def split (b:E ≃ (Fin d→F)) (Y:Fin s→Fin n→E):Fin n→Vec F (s*d) :=
  fun j u => b (Y (finProdFinEquiv.symm u).1 j) (finProdFinEquiv.symm u).2
def combine (b:E ≃ (Fin d→F)) (X:Block F (s*d) k):Fin s→Fin k→E :=
  fun i a => b.symm fun u => X a (finProdFinEquiv (i,u))
omit [Field F] [DecidableEq F] in
theorem combine_split (b:E ≃ (Fin d→F)) (X:Fin s→Fin k→E) :
    combine b (split b X)=X:=by
  funext i a
  simp [combine,split]
def decode (b:E ≃ (Fin d→F)) (a:Fin n→Vec F k)
    (Y:Fin s→Fin n→E) (S:Finset (Fin n)):Option (Fin s→Fin k→E) :=
  (recover a (split b Y) S).map (combine b)
def encoded (r:Rows F n k) (b:E ≃ (Fin d→F)) (X:Fin s→Fin k→E) :=
  fun i j => Lvm6.ProjectedCode.extend r b s X j i
open ProjectedMatrix.Puncture in
theorem agrees {ι κ:Type} [Fintype ι] {Y W:ι→κ→E}
    {Ω:Finset κ} {j:κ} (h:j∈agree Ω Y W) : ∀ i,W i j=Y i j:=by
  classical
  exact (mem_filter.mp h).2
open ProjectedMatrix.Puncture in
theorem decode_ok (r:Rows F n k) {A L:ℕ} (hr:Scalar r A L 5171)
    (b:E ≃ (Fin d→F)) (X:Fin s→Fin k→E) (Y:Fin s→Fin n→E)
    (Ω S:Finset (Fin n)) (hS:10044≤S.card)
    (hD:(S \ agree Ω Y (encoded r b X)).card≤4) :
    decode b (coeff r) Y S=some X:=by
  have h:=recover_ok r hr (split b Y) S _ (split b X) hS hD
  unfold decode
  rw [h,Option.map_some,combine_split]
  intro j hj u
  have hy:=agrees hj (finProdFinEquiv.symm u).1
  simp only [split,← hy,encoded,extend,Equiv.apply_symm_apply]
open ProjectedScalar ProjectedScalar.Gain ProjectedScalar.Probe ProjectedScalar.SoundFold
open ProjectedMatrix.Puncture
def observed [Field E] [DecidableEq E] {m:ℕ} (w:Received E m n)
    (x:E) (u:Table E m):Finset (Fin n) :=
  w.sites.filter fun i => w.enc i u=w.left i + x * w.right i
theorem observed_eq [Field E] [DecidableEq E] {m:ℕ} (w:Received E m n)
    (x:E) (u:Table E m):observed w x u=child w x u:=rfl
theorem from_fourth [Field E] [DecidableEq E]
    (r:Rows F (2^21) 4096) (hr:Scalar r 12905 3367 5171)
    (b:E ≃ (Fin 2→F)) (X:Fin 16→Fin 4096→E)
    (Y:Fin 16→Fin (2^21)→E) (Ω:Finset (Fin (2^21)))
    (w:Received E 12 (2^21)) (v₀ v₁:Table E 12)
    (hg:parent w v₀ v₁=agree Ω Y (encoded r b X))
    (x:E) (u:Table E 12) (hu:12909≤(child w x u).card)
    (hl:(child w x u \ parent w v₀ v₁).card≤4) :
    decode b (coeff r) Y (observed w x u)=some X:=by
  rw [observed_eq]
  exact decode_ok r hr b X Y Ω _ (le_trans (by decide:10044≤12909) hu)
    (by rw [← hg]; exact hl)
theorem invert [Field E] [DecidableEq E]
    (r:Rows F (2^21) 4096) (hr:Scalar r 12905 3367 5171)
    (b:E ≃ (Fin 2→F))
    (Y:Fin 16→Fin (2^21)→E) (Ω:Finset (Fin (2^21)))
    (w:Received E 12 (2^21)) (x:E) (u:Table E 12)
    (hu:12909≤(child w x u).card)
    {t:Draws E 12 4} {w₀ w₁:Table E 12} {σ:E}
    {a:Fin 4→Fin 2→E} {g:Fin 2→E}
    (h:reverseStep w t w₀ w₁ σ a g 12905 4 x u) :
    ∃ v₀ v₁,u=v₀ + x • v₁ ∧
      12905≤(parent w v₀ v₁).card ∧
      (∀ X:Fin 16→Fin 4096→E,parent w v₀ v₁=agree Ω Y (encoded r b X) →
        decode b (coeff r) Y (observed w x u)=some X):=by
  obtain ⟨v₀,v₁,he,ha,_,hl,_⟩:=h
  exact ⟨v₀,v₁,he,ha,fun X hg => from_fourth r hr b X Y Ω w v₀ v₁ hg x u hu hl⟩
omit [DecidableEq F] [Field F] in
theorem trial_equations (i:Fin 32) (hi:i∈ids) (data:Site→Row F d k) :
    (system data i).length=5184:=by
  let ids':=(List.finRange 31).filter fun g => (Five.mask i).testBit g.val
  have nd:ids'.Nodup:=(List.nodup_finRange _).filter _
  have eq:ids'.toFinset=Five.selected i:=by
    ext g
    simp [ids',Five.selected]
  have hl:ids'.length=16:=by
    rw [← List.toFinset_card_of_nodup nd,eq,Five.sixteen i ((active _).mp hi)]
  have shape (gs:List (Fin 31)) :
      (gs.flatMap fun g => (List.finRange 324).map fun u => (g,u)).length=gs.length*324:=by
    induction gs with
    | nil => simp
    | cons a gs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,
        List.length_cons,ih]
      omega
  rw [system,List.length_map,locations,shape,hl]
theorem trial_bound:ids.length=31∧31*324≤12909∧5184-4 > 5171:=by
  simp [ids]
omit [DecidableEq F] in
theorem matrix_eq (r:Rows F n k) (a:Fin n→Vec F k)
    (h : ∀ j v,dot (a j) v=r j v):a=coeff r:=by
  funext j i
  simpa [dot_sum,Pi.single_apply,coeff] using h j (Pi.single i 1)
end ProjectedMiddleRecovery
