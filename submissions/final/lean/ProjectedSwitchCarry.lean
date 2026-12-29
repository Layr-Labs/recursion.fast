import ProjectedSwitch

-- ProjectedSwitchBind.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def order:(Fin 32→E2) ≃ Points where
  toFun a:=(fun i => a (Fin.castAdd 16 i),fun i => a (Fin.natAdd 16 i))
  invFun z:=Fin.append z.1 z.2
  left_inv a:=by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp only [Fin.append_left]
    · intro j; simp only [Fin.append_right]
  right_inv u:=by simp only [Fin.append_left,Fin.append_right,Prod.mk.eta]
open LeanVM.Protocol.Whir (bitsEquiv)
def bits:(Fin 16→Bool) ≃ Fin 65536:=bitsEquiv 16
def probe (u:Point):Row :=
  fun j => ProjectedScalar.mleWeight u (bits.symm j)
def tab (x:Row) (i:Fin 16→Bool):=x (bits i)
theorem tab_injective:Function.Injective tab:=by
  intro x y h
  funext j
  simpa only [tab,Equiv.apply_symm_apply] using congrFun h (bits.symm j)
theorem probe_eval (u:Point) (x:Row) :
    inner (probe u) x=Whir.mleEval u (tab x):=by
  unfold inner
  rw [← bits.sum_comp]
  simp only [probe,Equiv.symm_apply_apply,Whir.mleEval,Whir.mlePoly,LinearMap.coe_mk,
    AddHom.coe_mk,map_sum,map_mul,MvPolynomial.eval_C,map_prod]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm]
  unfold tab ProjectedScalar.mleWeight
  refine congrArg (fun a => x (bits i) * a) ?_
  refine prod_congr rfl fun j _ => ?_
  split <;> simp
def roots (x y:Row) :=
  univ.filter fun u:Point => inner (probe u) x=inner (probe u) y
theorem roots_card {x y:Row} (hne:x≠y) :
    (roots x y).card≤16 * Fintype.card E2 ^ 15:=by
  simp only [roots,probe_eval]
  exact Whir.card_mle_eq_le (k:=15) (tab_injective.ne hne)
def collide (s:Finset Row):Finset Points :=
  univ.filter fun u:Points => ∃ x∈s,∃ y∈s,x≠y ∧
    inner (probe u.1) x=inner (probe u.1) y∧inner (probe u.2) x=inner (probe u.2) y
theorem collide_pair (s:Finset Row) (hs:s.card=2) :
    (collide s).card≤(16 * Fintype.card E2 ^ 15)^2:=by
  obtain ⟨x,y,hne,rfl⟩:=card_eq_two.mp hs
  have hsub:collide {x,y} ⊆ roots x y ×ˢ roots x y:=by
    intro u hu
    obtain ⟨a,ha,b,hb,hab,e₁,e₂⟩:=(mem_filter.mp hu).2
    simp only [mem_insert,mem_singleton] at ha hb
    simp only [mem_product,roots,mem_filter,mem_univ,true_and]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact ⟨e₁,e₂⟩
    · exact ⟨e₁.symm,e₂.symm⟩
    · exact absurd rfl hab
  refine (card_le_card hsub).trans ?_
  rw [card_product,sq (16 * _)]
  exact Nat.mul_le_mul (roots_card hne) (roots_card hne)
theorem collision_bound {S:Finset Row} (hs:S.card≤3367) :
    (collide S).card≤Nat.choose 3367 2 * (16 * Fintype.card E2 ^ 15)^2:=by
  have hsub:collide S ⊆ (S.powersetCard 2).biUnion collide:=by
    intro u hu
    obtain ⟨x,hx,y,hy,hne,e₁,e₂⟩:=(mem_filter.mp hu).2
    refine mem_biUnion.mpr ⟨{x,y},mem_powersetCard.mpr ⟨?_,card_pair hne⟩,
      mem_filter.mpr ⟨mem_univ _,x,by simp,y,by simp,hne,e₁,e₂⟩⟩
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ collide _ (fun s h =>
    collide_pair s (mem_powersetCard.mp h).2)).trans ?_
  rw [card_powersetCard]
  exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 hs)
def reply (u:Points) (x:Row):=(inner (probe u.1) x,inner (probe u.2) x)
def pinned (S:Finset Row) (u:Points) (a:E2 × E2):=S.filter fun x => reply u x=a
theorem pin_unique {S:Finset Row} {u:Points} (hu:u∉collide S) (a:E2 × E2) :
    (pinned S u a).card≤1:=by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,he⟩:=mem_filter.mp hx
  obtain ⟨hy,hf⟩:=mem_filter.mp hy
  by_contra hn
  have h:=he.trans hf.symm
  exact hu (mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,hn,Prod.mk.inj h⟩)
end
end Lvm6.ProjectedSwitch
end

-- ProjectedSwitchCarry.lean
section
namespace Lvm6.ProjectedSwitch
open LeanVM.Parameters Finset ProjectedMatrix.Puncture
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
open ProjectedTerminal (batch failures batch_sound outer_count)
section Combine
variable {n:ℕ}
def combine (A:Fin (n+1)→Row) (z:E2):Row :=
  fun j => batch (fun i => A i j) z
def residual (A:Fin (n+1)→Row) (y:Fin (n+1)→E2) (x:Row) :
    Fin (n+1)→E2:=fun i => inner (A i) x - y i
theorem combine_residual (A:Fin (n+1)→Row) (y:Fin (n+1)→E2) (x:Row) (z:E2) :
    batch (residual A y x) z=inner (combine A z) x - batch y z:=by
  simp only [residual,inner,combine,batch,sub_mul,sum_sub_distrib]
  refine congrArg (fun a => a - ∑ i,y i * z ^ i.val) ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
theorem check_batch {A:Fin (n+1)→Row} {y:Fin (n+1)→E2} {x:Row} {z:E2}
    {S:Finset Row} (hz:z∉failures S (residual A y)) (hx:x∈S) :
    inner (combine A z) x=batch y z ↔ ∀ i,inner (A i) x=y i:=by
  rw [← sub_eq_zero,← combine_residual]
  constructor
  · intro he
    exact fun i => sub_eq_zero.mp (batch_sound hz hx he i)
  · intro h
    simp only [batch,residual,h,sub_self,zero_mul,sum_const_zero]
end Combine
abbrev Outer:=ProjectedPack.Outer
def opening (R:Outer) (j:Site):Row :=
  fun i => ProjectedPack.embed (R j (Pi.single i 1))
private theorem linear_sum {n k:ℕ} (R:ProjectedCode.Rows ProjectedPack.H n k) (j:Fin n)
    (x:Fin k→E2) :
    (∑ i,ProjectedPack.embed (R j (Pi.single i 1)) * x i)=ProjectedPack.linear R x j:=rfl
theorem opened (R:Outer) (j:Site) (x:Row) :
    inner (opening R j) x=ProjectedPack.linear R x j:=linear_sum R j x
variable {b:ℕ}
def sequence {α:Type} (w:α) (y:Fin b→α) (a:α × α):Fin (b+2+1)→α :=
  Fin.cons w (Fin.append y ![a.1,a.2])
theorem sequence_zero {α:Type} (w:α) (y:Fin b→α) (a:α × α) :
    sequence w y a 0=w:=by simp only [sequence,Fin.cons_zero]
theorem sequence_query {α:Type} (w:α) (y:Fin b→α) (a:α × α) (i:Fin b) :
    sequence w y a (Fin.castAdd 2 i).succ=y i:=by
  simp only [sequence,Fin.cons_succ,Fin.append_left]
theorem sequence_bind {α:Type} (w:α) (y:Fin b→α) (a:α × α) (i:Fin 2) :
    sequence w y a (Fin.natAdd b i).succ = ![a.1,a.2] i:=by
  simp only [sequence,Fin.cons_succ,Fin.append_right]
def weights (R:Outer) (w:Row) (J:Fin b→Site) (u:Points) :=
  sequence w (fun i => opening R (J i)) (probe u.1,probe u.2)
theorem split_general {α β:Type} (l:α→β) (w:α) (σ:β)
    (J:Fin b→α) (y:Fin b→β) (u:α × α) (a:β × β) :
    (∀ i,l (sequence w J u i)=sequence σ y a i) ↔
      l w=σ∧(∀ i,l (J i)=y i)∧(l u.1,l u.2)=a:=by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · simpa only [sequence_zero] using h 0
    · intro i
      simpa only [sequence_query] using h (Fin.castAdd 2 i).succ
    · apply Prod.ext
      · have he:=h (Fin.natAdd b (0:Fin 2)).succ
        rw [sequence_bind,sequence_bind] at he
        exact he
      · have he:=h (Fin.natAdd b (1:Fin 2)).succ
        rw [sequence_bind,sequence_bind] at he
        exact he
  · rintro ⟨hw,hj,ha⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [sequence_zero,sequence_zero,hw]
    · refine Fin.addCases (fun p => ?_) (fun p => ?_) j
      · rw [sequence_query,sequence_query,hj]
      · rw [sequence_bind,sequence_bind]
        fin_cases p
        · exact congrArg Prod.fst ha
        · exact congrArg Prod.snd ha
theorem split_claim (R:Outer) (w x:Row) (σ:E2) (J:Fin b→Site) (y:Fin b→E2)
    (u:Points) (a:E2 × E2) :
    (∀ i,inner (weights R w J u i) x=sequence σ y a i) ↔
      inner w x=σ∧(∀ i,ProjectedPack.linear R x (J i)=y i)∧reply u x=a:=by
  exact (split_general (fun v => inner v x) w σ (fun i => opening R (J i)) y
    (probe u.1,probe u.2) a).trans (by simp only [opened,reply])
def carried (Y:Partial) (R:Outer) (w:Row) (σ:E2) (J:Fin b→Site)
    (y:Fin b→E2) (u:Points) (a:E2 × E2) (z:E2) :=
  initial Y (combine (weights R w J u) z) (batch (sequence σ y a) z)
def carryBad (r:Middle) (Y:Partial) (R:Outer) (w:Row) (σ:E2) (J:Fin b→Site)
    (y:Fin b→E2) (u:Points) (a:E2 × E2) :=
  failures (candidates r Y) (residual (weights R w J u) (sequence σ y a))
variable {r:Middle} {D:Decoder} {Y:Partial} {R:Outer} {w:Row}
  {σ:E2} {J:Fin b→Site} {y:Fin b→E2} {u:Points} {a:E2 × E2} {z:E2}
theorem carry_count (hr:Valid r) (hb:b≤25) :
    (carryBad r Y R w σ J y u a).card≤3367 * 27 :=
  outer_count _ _ (list_size hr Y) (by omega)
theorem recover (hd:Function.LeftInverse D (linear r))
    (hz:z∉carryBad r Y R w σ J y u a) (W:Word) :
    valid (code r) (sites Y) 12905 D (carried Y R w σ J y u a z) W ↔
      let x:=flatten D W
      encoded r (reshape x)=W∧x∈pinned (candidates r Y) u a ∧
      inner w x=σ ∧ ∀ i,ProjectedPack.linear R x (J i)=y i:=by
  rw [carried,initial_valid hd]
  simp only [pinned,mem_filter]
  constructor
  · rintro ⟨he,hx,hb⟩
    obtain ⟨hm,ho,hp⟩:=(split_claim _ _ _ _ _ _ _ _).mp ((check_batch hz hx).mp hb)
    exact ⟨he,⟨hx,hp⟩,hm,ho⟩
  · rintro ⟨he,⟨hx,hp⟩,hm,ho⟩
    exact ⟨he,hx,(check_batch hz hx).mpr ((split_claim _ _ _ _ _ _ _ _).mpr ⟨hm,ho,hp⟩)⟩
theorem honest (hd:Function.LeftInverse D (linear r)) {x:Row}
    (hx:x∈candidates r Y) (hm:inner w x=σ)
    (ho : ∀ i,ProjectedPack.linear R x (J i)=y i) (hp:reply u x=a) :
    valid (code r) (sites Y) 12905 D (carried Y R w σ J y u a z) (encoded r (reshape x)):=by
  rw [carried,initial_encoded hd]
  refine ⟨hx,?_⟩
  rw [← sub_eq_zero,← combine_residual]
  have h:=(split_claim R w x σ J y u a).mpr ⟨hm,ho,hp⟩
  simp only [batch,residual,h,sub_self,zero_mul,sum_const_zero]
end
end Lvm6.ProjectedSwitch
end
