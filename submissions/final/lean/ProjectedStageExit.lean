import ProjectedStage

-- ProjectedDraws.lean
section
namespace ProjectedMatrix.Puncture
open Finset Lvm6.ProjectedLedger
open ProjectedScalar (fraction)
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [Fintype F] [CharP F 2] {b k n A p:ℕ}
theorem field_room (s:Stage) :
    (s.size+1)*(s.size+1) < q∧s.n+1 < q:=by
  cases s <;> decide +kernel
def afterShear (hb:4≤b) (S:State F (b*2) k n)
    (R:ShearMatrix b F) (g:Fin 2→F) (x:F):State F b k n where
  Y:=projectRows (shearP hb R x) S.Y
  a:=shearWeights hb (halves S.a) R x
  σ:=evalShear (wireShear S.σ (g 0) (g 1)) x
def afterTrace (S:State F 4 k n) (g:Fin 4→F) (p:Triple F):State F 2 k n where
  Y:=projectRows (traceP p) S.Y
  a:=traceWeights (halves S.a) p
  σ:=traceEval (S.σ,g 0,g 1,g 2,g 3) p
theorem step_shear (hb:4≤b) {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {D:(Fin n→F) →ₗ[F] (Fin k→F)} (S:State F (b*2) k n)
    (R:ShearMatrix b F) (g:Fin 2→F) (x:F)
    (hr:R∉shearFailures hb C Ω A (halves S.Y).1 (halves S.Y).2)
    (hx:x∉shearForgery hb D (halves S.a) R (wireShear S.σ (g 0) (g 1))
      (parents C Ω A (halves S.Y))) :
    pulls C Ω A D S (afterShear hb S R g x) (projectRows (shearP hb R x)):=by
  rintro W ⟨hw,ha,hc⟩
  obtain ⟨M,hm,he,hj,_,hσ⟩:=reverse_shear hr hx hw ha hc
  refine ⟨merge M,parent_valid hm hσ,?_,?_⟩
  · rwa [projectRows,halves_merge]
  · rw [← joint_halves,halves_merge]
    exact hj
theorem step_trace {C:Code F (Fin n)} {Ω:Finset (Fin n)}
    {D:(Fin n→F) →ₗ[F] (Fin k→F)} (S:State F 4 k n)
    (g:Fin 4→F) (t:Triple F)
    (ht:t∉traceFailures C Ω A (halves S.Y).1 (halves S.Y).2 ∪
      traceForgery D (halves S.a) (S.σ,g 0,g 1,g 2,g 3) (parents C Ω A (halves S.Y))) :
    pulls C Ω A D S (afterTrace S g t) (projectRows (traceP t)):=by
  rintro W ⟨hw,ha,hc⟩
  obtain ⟨M,hm,he,hj,_,hσ⟩:=reverse_trace ht hw ha hc
  refine ⟨merge M,parent_valid hm hσ,?_,?_⟩
  · rw [projectRows,halves_merge]; exact he
  · rw [← joint_halves (b:=2),halves_merge]
    exact hj
variable {s:Stage}
omit [Field F] [CharP F 2] in
theorem rate_shear (hq:Fintype.card F=q)
    (B:Finset (Fin p→F))
    (he:B.card * (q * (q-s.n))≤q^p * s.size) :
    fraction B≤shear s:=by
  have hn:=(field_room s).2
  have hn':(s.n:ℚ) < q:=by exact_mod_cast (show s.n < q by omega)
  have hq':(0:ℚ) < q:=by exact_mod_cast (show 0 < q by omega)
  rw [fraction,shear,Fintype.card_fun,Fintype.card_fin,hq,Nat.cast_pow,
    div_le_div_iff₀ (by positivity) (mul_pos hq' (sub_pos.mpr hn')),mul_comm (s.size:ℚ)]
  rw [← Nat.cast_sub (show s.n≤q by omega)]
  exact_mod_cast he
omit [Field F] [CharP F 2] in
theorem rate_scalar (hq:Fintype.card F=q) (B:Finset F) (he:B.card≤s.size * 2) :
    fraction B≤scalar s:=by
  rw [fraction,scalar,hq,mul_comm]
  exact div_le_div_of_nonneg_right (by exact_mod_cast he) (by positivity)
theorem sparse_round (hq:Fintype.card F=q) (hb:4≤b)
    (draw:ShearDraw p b s.n s.size) {C:Code F (Fin s.n)}
    (hl:listBound C s.agreement s.size) (Ω:Finset (Fin s.n))
    (D:(Fin s.n→F) →ₗ[F] (Fin k→F)) (S:State F (b*2) k s.n) :
    ∃ B:Finset (Fin (p+4*b)→F),fraction B≤shear s ∧
    ∀ tape∉B,∀ g:Fin 2→F,
    ∃ X:Finset F,fraction X≤scalar s ∧ ∀ x∉X,
      pulls C Ω s.agreement D S (afterShear hb S (readShear p b tape) g x)
        (projectRows (shearP hb (readShear p b tape) x)):=by
  have hΩ:Ω.card≤s.n:=by simpa using card_le_univ Ω
  let R:=shearFailures hb C Ω s.agreement (halves S.Y).1 (halves S.Y).2
  refine ⟨univ.filter fun w => readShear p b w∈R,rate_shear hq _ ?_,?_⟩
  · exact shear_draw_count draw hq R (shear_bound hb hΩ hl _ _)
  intro tape ht g
  have hc:=parent_count hl ((field_room s).1.trans_eq hq.symm) Ω (halves S.Y)
  refine ⟨_,rate_scalar hq _ (shear_forgery_bound hb D (halves S.a) (readShear p b tape)
    (wireShear S.σ (g 0) (g 1)) hc),?_⟩
  intro x hx
  exact step_shear hb S _ g x (fun h => ht (mem_filter.mpr ⟨mem_univ _,h⟩)) hx
omit [Field F] [CharP F 2] in
theorem rate_trace (hq:Fintype.card F=q) (B G:Finset (Triple F))
    (hb:B.card * (q^2 - (s.n+1)*q)≤q^2 * (q^2*s.size))
    (hg:G.card≤s.size * (q^2 * 2)):fraction (B∪G)≤traceZero s:=by
  have hn:=(field_room s).2
  have hn':(s.n:ℚ)+1 < q:=by exact_mod_cast hn
  have hq':(0:ℚ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hc:(Fintype.card (Triple F):ℚ)=(q:ℚ)^3:=by
    simp only [Triple,Fintype.card_prod,hq,Nat.cast_mul]
    ring
  have hb':B.card * (q - (s.n+1))≤q^3 * s.size:=by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
    rw [Nat.mul_assoc,Nat.sub_mul,← pow_two]
    exact hb.trans_eq (by ring)
  rw [fraction,traceZero,hc]
  refine le_trans (div_le_div_of_nonneg_right
    (show ((B∪G).card:ℚ)≤B.card + (G.card:ℚ) by exact_mod_cast card_union_le B G)
    (by positivity)) ?_
  rw [add_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by linarith),sub_sub,
      ← Nat.cast_one (R:=ℚ),← Nat.cast_add,← Nat.cast_sub hn.le,mul_comm (s.size:ℚ)]
    exact_mod_cast hb'
  · rw [scalar,div_le_div_iff₀ (by positivity) hq']
    have hg':(G.card:ℚ)≤(s.size:ℚ)*(q^2 * (2:ℚ)):=by exact_mod_cast hg
    exact (mul_le_mul_of_nonneg_right hg' hq'.le).trans_eq (by ring)
def tripleOrder (F:Type):(Fin 3→F) ≃ Triple F where
  toFun p:=(p 0,p 1,p 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv p:=by funext i; fin_cases i <;> rfl
  right_inv _:=rfl
theorem trace_round (hq:Fintype.card F=q) {C:Code F (Fin s.n)}
    (hl:listBound C s.agreement s.size) (Ω:Finset (Fin s.n))
    (D:(Fin s.n→F) →ₗ[F] (Fin k→F)) (S:State F 4 k s.n) (g:Fin 4→F) :
    ∃ B:Finset (Fin 3→F),fraction B≤traceZero s ∧
    ∀ tape∉B,pulls C Ω s.agreement D S (afterTrace S g (tripleOrder F tape))
      (projectRows (traceP (tripleOrder F tape))):=by
  have hΩ:Ω.card≤s.n:=by simpa using card_le_univ Ω
  have hc:=parent_count hl ((field_room s).1.trans_eq hq.symm) Ω (halves (b:=2) S.Y)
  let B:=traceFailures C Ω s.agreement (halves S.Y).1 (halves S.Y).2
  let G:=traceForgery D (halves S.a) (S.σ,g 0,g 1,g 2,g 3) (parents C Ω s.agreement (halves S.Y))
  refine ⟨(B∪G).map (tripleOrder F).symm.toEmbedding,?_,?_⟩
  · rw [fraction,card_map,Fintype.card_congr (tripleOrder F)]
    apply rate_trace hq
    · rw [← hq]
      exact trace_bound hΩ hl _ _
    · rw [← hq]
      exact trace_forgery_bound _ _ _ hc
  intro tape ht
  exact step_trace S g _ (fun h => ht (mem_map.mpr ⟨_,h,(tripleOrder F).symm_apply_apply tape⟩))
end
end ProjectedMatrix.Puncture
end

-- ProjectedReverse.lean
section
namespace ProjectedMatrix.Puncture
open Finset Lvm6.ProjectedLedger
open ProjectedScalar (fraction)
open scoped Classical
noncomputable section
variable {F:Type} [Field F] [Fintype F] [CharP F 2] {k n A:ℕ}
def reserve:Stage→ℕ | .outer => 60 | .middle => 0
theorem firstDraw (s:Stage):ShearDraw (reserve s) 8 s.n s.size:=by
  cases s
  · exact .outerFirst
  · exact .middleFirst
theorem secondDraw (s:Stage):ShearDraw 0 4 s.n s.size:=by
  cases s
  · exact .outerSecond
  · exact .middleSecond
def state8 (s:Stage) (S:State F 16 k n) (t₀:Fin (reserve s+32)→F) (g₀:Fin 2→F) (x₀:F) :=
  afterShear (b:=8) (by decide) S (readShear (reserve s) 8 t₀) g₀ x₀
def state4 (S:State F 8 k n) (t₁:Fin 16→F) (g₁:Fin 2→F) (x₁:F) :=
  afterShear (b:=4) (by decide) S (readShear 0 4 t₁) g₁ x₁
def state2 (S:State F 4 k n) (g₂:Fin 4→F) (t₂:Fin 3→F) :=
  afterTrace S g₂ (tripleOrder F t₂)
def firstThree (s:Stage) (t₀:Fin (reserve s+32)→F) (x₀:F)
    (t₁:Fin 16→F) (x₁:F) (t₂:Fin 3→F) :
    Group F 16 n→Group F 2 n :=
  projectRows (traceP (tripleOrder F t₂)) ∘ projectRows (shearP (by decide:4≤4)
    (readShear 0 4 t₁) x₁) ∘ projectRows (shearP (by decide:4≤8)
      (readShear (reserve s) 8 t₀) x₀)
theorem matrix_rounds (s:Stage) (hq:Fintype.card F=q) {C:Code F (Fin s.n)}
    (hl:listBound C s.agreement s.size) (Ω:Finset (Fin s.n))
    (D:(Fin s.n→F) →ₗ[F] (Fin k→F)) (S:State F 16 k s.n) :
    ∃ B₀:Finset (Fin (reserve s+32)→F),fraction B₀≤shear s ∧
    ∀ t₀∉B₀,∀ g₀:Fin 2→F,
    ∃ X₀:Finset F,fraction X₀≤scalar s ∧ ∀ x₀∉X₀,
    ∃ B₁:Finset (Fin 16→F),fraction B₁≤shear s ∧
    ∀ t₁∉B₁,∀ g₁:Fin 2→F,
    ∃ X₁:Finset F,fraction X₁≤scalar s ∧ ∀ x₁∉X₁,
    ∀ g₂:Fin 4→F,
    ∃ B₂:Finset (Fin 3→F),fraction B₂≤traceZero s ∧ ∀ t₂∉B₂,
    pulls C Ω s.agreement D S
      (state2 (state4 (state8 s S t₀ g₀ x₀) t₁ g₁ x₁) g₂ t₂)
      (firstThree s t₀ x₀ t₁ x₁ t₂):=by
  obtain ⟨B₀,e₀,r₀⟩:=sparse_round hq (by decide:4≤8) (firstDraw s) hl Ω D S
  refine ⟨B₀,e₀,?_⟩
  intro t₀ ht₀ g₀
  obtain ⟨X₀,c₀,h₀⟩:=r₀ t₀ ht₀ g₀
  refine ⟨X₀,c₀,?_⟩
  intro x₀ hx₀
  obtain ⟨B₁,e₁,r₁⟩:=sparse_round hq (by decide:4≤4) (secondDraw s) hl Ω D
    (state8 s S t₀ g₀ x₀)
  refine ⟨B₁,e₁,?_⟩
  intro t₁ ht₁ g₁
  obtain ⟨X₁,c₁,h₁⟩:=r₁ t₁ ht₁ g₁
  refine ⟨X₁,c₁,?_⟩
  intro x₁ hx₁ g₂
  obtain ⟨B₂,e₂,h₂⟩:=trace_round hq hl Ω D
    (state4 (state8 s S t₀ g₀ x₀) t₁ g₁ x₁) g₂
  exact ⟨B₂,e₂,fun t₂ ht₂ => pulls_trans (pulls_trans (h₀ x₀ hx₀)
    (h₁ x₁ hx₁)) (h₂ t₂ ht₂)⟩
end
end ProjectedMatrix.Puncture
end

-- ProjectedStageExit.lean
section
namespace ProjectedMatrix.Puncture
open Finset Lvm6.ProjectedLedger ProjectedScalar ProjectedScalar.Probe ProjectedScalar.Gain
noncomputable section
variable {F:Type} [Field F] [DecidableEq F] {k n m b A:ℕ}
abbrev Encoder (F:Type) [Field F] (k n:ℕ):=(Fin k→F) →ₗ[F] (Fin n→F)
def terminalRow (E:Encoder F k n) (e:Fin k ≃ (Fin m→Bool))
    (Ω:Finset (Fin n)) (S:State F 2 k n):Received F m n where
  sites:=Ω
  left:=S.Y 0
  right:=S.Y 1
  enc j:=(LinearMap.proj j).comp (E.comp (LinearMap.funLeft F F e))
def weightRow (e:Fin k ≃ (Fin m→Bool)) (S:State F 2 k n) (i:Fin 2):Table F m :=
  S.a i ∘ e.symm
def pairWord (E:Encoder F k n) (e:Fin k ≃ (Fin m→Bool)) (u v:Table F m) :
    Group F 2 n := ![E (u ∘ e),E (v ∘ e)]
theorem pair_agree (E:Encoder F k n) (e:Fin k ≃ (Fin m→Bool))
    (Ω:Finset (Fin n)) (T:State F 2 k n) (u v:Table F m) :
    agree Ω T.Y (pairWord E e u v)=parent (terminalRow E e Ω T) u v:=by
  ext j
  rw [coord,parent,mem_filter]
  exact and_congr Iff.rfl ⟨fun h => ⟨h 0,h 1⟩,fun h i => by
    fin_cases i
    · exact h.1
    · exact h.2⟩
omit [DecidableEq F] in
theorem pair_score {E:Encoder F k n} {D:Encoder F n k}
    (hd:Function.LeftInverse D E) (e:Fin k ≃ (Fin m→Bool))
    (T:State F 2 k n) (u v:Table F m) :
    score T.a (unpackRows D (pairWord E e u v)) =
    ProjectedScalar.dot (weightRow e T 0) u + ProjectedScalar.dot (weightRow e T 1) v:=by
  simp only [score,rowSum,Fin.sum_univ_two,unpackRows,pairWord,
    Matrix.cons_val_zero,Matrix.cons_val_one,hd _,sum_add_distrib]
  congr 1 <;> symm <;> unfold ProjectedScalar.dot <;> rw [← Equiv.sum_comp e] <;>
    simp only [weightRow,Function.comp_apply,Equiv.symm_apply_apply]
theorem reverse_stage {E:Encoder F k n} {D:Encoder F n k} (hd:Function.LeftInverse D E)
    (e:Fin k ≃ (Fin m→Bool)) {Ω:Finset (Fin n)}
    {S:State F 16 k n} {T:State F 2 k n} {fold:Group F 16 n→Group F 2 n}
    (h:pulls (LinearMap.range E) Ω A D S T fold)
    {z:SoundFold.Draws F m 4} {a:Fin 4→Fin 2→F} {g:Fin 2→F} {loss:ℕ}
    {x:F} {u:Table F m}
    (h':reverseStep (terminalRow E e Ω T) z (weightRow e T 0) (weightRow e T 1)
      T.σ a g A loss x u) :
    let H:=child (terminalRow E e Ω T) x u
    ∃ W,valid (LinearMap.range E) Ω A D S W∧agree Ω S.Y W ⊆ H ∧
      (H \ agree Ω S.Y W).card≤loss ∧
      u ∘ e=D (fold W 0) + x • D (fold W 1):=by
  obtain ⟨v₀,v₁,hu,hA,hsub,hl,hσ,_⟩:=h'
  have good:valid (LinearMap.range E) Ω A D T (pairWord E e v₀ v₁):=by
    rw [valid,pair_agree,pair_score hd]
    refine ⟨?_,hA,hσ⟩
    intro i
    fin_cases i
    · exact ⟨v₀ ∘ e,rfl⟩
    · exact ⟨v₁ ∘ e,rfl⟩
  obtain ⟨W,hw,he,hs⟩:=h _ good
  refine ⟨W,hw,?_⟩
  rw [hs,pair_agree,he]
  refine ⟨hsub,hl,?_⟩
  rw [hu]
  simp only [pairWord,Matrix.cons_val_zero,Matrix.cons_val_one,hd _]
  rfl
section WithList
variable [Fintype F] [CharP F 2]
open Lvm6.ProjectedCode (Whole)
omit [CharP F 2] [Fintype F] [Field F] [DecidableEq F] in
theorem table_distinct {e:Fin k ≃ (Fin m→Bool)} {u v:Table F m} (h:u≠v) :
    u ∘ e≠v ∘ e:=fun he => h (funext fun j => by
      obtain ⟨i,rfl⟩:=e.surjective j
      exact congrFun he i)
omit [CharP F 2] in
theorem terminal_cert {E:Encoder F k n} {L z:ℕ} (e:Fin k ≃ (Fin m→Bool))
    (Ω:Finset (Fin n)) (T:State F 2 k n) (hc:Whole E A L z) :
    zeroCap (terminalRow E e Ω T) z ∧
    ∀ r:Fin n→F,(univ.filter fun u:Table F m =>
      A≤(univ.filter fun i => (terminalRow E e Ω T).enc i u=r i).card).card≤L:=by
  constructor
  · intro u hu
    apply le_trans _ (hc.distance _ _ (table_distinct (e:=e) hu))
    refine card_le_card ?_
    intro i hi
    have h:E (u ∘ e) i=0:=(mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [h,show (0:Table F m) ∘ e=0 from rfl,map_zero];rfl⟩
  · intro r
    let P:=fun u:Table F m => u ∘ e
    have hinj:Function.Injective P:=fun _ _ h => by
      by_contra ne
      exact table_distinct (e:=e) ne h
    rw [← card_image_of_injective _ hinj]
    refine hc.card_le (fun i => some (r i)) _ ?_
    intro x hx
    obtain ⟨u,hu,rfl⟩:=mem_image.mp hx
    refine (mem_filter.mp hu).2.trans (card_le_card ?_)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,congrArg some (mem_filter.mp hi).2⟩
def repaired (E:Encoder F k n) (D:Encoder F n k) (e:Fin k ≃ (Fin m→Bool))
    (Ω:Finset (Fin n)) (A loss:ℕ) (S:State F 16 k n) (T:State F 2 k n)
    (fold:Group F 16 n→Group F 2 n) (x:F) (u:Table F m):Prop :=
  let H:=child (terminalRow E e Ω T) x u
  ∃ W,valid (LinearMap.range E) Ω A D S W∧agree Ω S.Y W ⊆ H ∧
    (H \ agree Ω S.Y W).card≤loss∧u ∘ e=D (fold W 0) + x • D (fold W 1)
def lastRound (s:Stage) (E:Encoder F k s.n) (D:Encoder F s.n k)
    (e:Fin k ≃ (Fin s.m→Bool)) (Ω:Finset (Fin s.n))
    (S:State F 16 k s.n) (T:State F 2 k s.n)
    (fold:Group F 16 s.n→Group F 2 s.n):Prop :=
  ∃ P:Finset (Fin (4*s.m)→F),fraction P≤fourPoints s ∧
  ∀ block∉P,∀ (a:Fin 4→Fin 2→F) (g:Fin 2→F),
  ∃ X:Finset F,fraction X≤lastScalar s ∧ ∀ x∉X,
  ∃ B:Finset F,fraction B≤lastBatch s ∧ ∀ β∉B,
  ∀ u:Table F s.m,s.agreement + s.loss≤(child (terminalRow E e Ω T) x u).card →
    ProjectedScalar.dot (nextWeight (probeOrder F s.m block) (weightRow e T 0) (weightRow e T 1) x β) u
      = nextTarget T.σ a g x β →
    repaired E D e Ω s.agreement s.loss S T fold x u
theorem fourth_step {s:Stage} {E:Encoder F k s.n} {D:Encoder F s.n k}
    (hq:Fintype.card F=q) (hd:Function.LeftInverse D E)
    (hc:Whole E s.agreement s.size (cap s)) (e:Fin k ≃ (Fin s.m→Bool))
    {Ω:Finset (Fin s.n)} {S:State F 16 k s.n} {T:State F 2 k s.n}
    {fold:Group F 16 s.n→Group F 2 s.n}
    (h:pulls (LinearMap.range E) Ω s.agreement D S T fold) :
    lastRound s E D e Ω S T fold:=by
  obtain ⟨hz,hl⟩:=terminal_cert e Ω T hc
  obtain ⟨P,hP,good⟩:=fourth s _ hq hz hl
  refine ⟨P,hP,?_⟩
  intro block hblock a g
  obtain ⟨X,hX,next⟩:=good block hblock (weightRow e T 0) (weightRow e T 1) T.σ a g
  refine ⟨X,hX,?_⟩
  intro x hx
  obtain ⟨B,hB,endStep⟩:=next x hx
  exact ⟨B,hB,fun β hβ u hu heq => reverse_stage hd e h (endStep β hβ u hu heq)⟩
end WithList
theorem four_rounds [Fintype F] [CharP F 2] (s:Stage)
    {E:Encoder F k s.n} {D:Encoder F s.n k} (hq:Fintype.card F=q)
    (hd:Function.LeftInverse D E) (hc:Lvm6.ProjectedCode.Whole E s.agreement s.size (cap s))
    (hl:listBound (LinearMap.range E) s.agreement s.size) (e:Fin k ≃ (Fin s.m→Bool))
    (Ω:Finset (Fin s.n)) (S:State F 16 k s.n) :
    ∃ B₀:Finset (Fin (reserve s+32)→F),fraction B₀≤shear s ∧
    ∀ t₀∉B₀,∀ g₀:Fin 2→F,
    ∃ X₀:Finset F,fraction X₀≤scalar s ∧ ∀ x₀∉X₀,
    ∃ B₁:Finset (Fin 16→F),fraction B₁≤shear s ∧
    ∀ t₁∉B₁,∀ g₁:Fin 2→F,
    ∃ X₁:Finset F,fraction X₁≤scalar s ∧ ∀ x₁∉X₁,
    ∀ g₂:Fin 4→F,
    ∃ B₂:Finset (Fin 3→F),fraction B₂≤traceZero s ∧ ∀ t₂∉B₂,
    lastRound s E D e Ω S
      (state2 (state4 (state8 s S t₀ g₀ x₀) t₁ g₁ x₁) g₂ t₂)
      (firstThree s t₀ x₀ t₁ x₁ t₂):=by
  obtain ⟨B₀,e₀,r₀⟩:=matrix_rounds s hq hl Ω D S
  refine ⟨B₀,e₀,?_⟩
  intro t₀ ht₀ g₀
  obtain ⟨X₀,c₀,h₀⟩:=r₀ t₀ ht₀ g₀
  refine ⟨X₀,c₀,?_⟩
  intro x₀ hx₀
  obtain ⟨B₁,e₁,r₁⟩:=h₀ x₀ hx₀
  refine ⟨B₁,e₁,?_⟩
  intro t₁ ht₁ g₁
  obtain ⟨X₁,c₁,h₁⟩:=r₁ t₁ ht₁ g₁
  refine ⟨X₁,c₁,?_⟩
  intro x₁ hx₁ g₂
  obtain ⟨B₂,e₂,h₂⟩:=h₁ x₁ hx₁ g₂
  exact ⟨B₂,e₂,fun t₂ ht₂ => fourth_step hq hd hc e (h₂ t₂ ht₂)⟩
end
end ProjectedMatrix.Puncture
end
