import PackedRank
namespace Lvm6.Hybrid.Decoder.Bounds
variable {i k a b c:Nat}
theorem below (h:k≤a) (hi:i<k:=by decide):i<a:=Nat.lt_of_lt_of_le hi h
theorem above (h:k≤a) (hi:i<k:=by decide):a≠i:=(below h hi).ne'
theorem apart (h:k≤a) (hi:i<k:=by decide):i≠a:=(below h hi).ne
theorem step (h:k≤a):k≤a+b:=Nat.le_trans h (Nat.le_add_right ..)
theorem offset (h:k≤a):k≤a+b+c:=step (step h)
theorem after (h:i<a):a+b≠i:=above (Nat.le_add_right ..) h
theorem before (h:i<a):i≠a+b:=apart (Nat.le_add_right ..) h
theorem diff (h:a<k):a-b<k:=Nat.lt_of_le_of_lt (Nat.sub_le ..) h
end Lvm6.Hybrid.Decoder.Bounds
section SourceV15RestoreTinyModel
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open Quad Eliminate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
variable {E:Type} [Field E] [DecidableEq E] {n c j:Nat}
abbrev Table (E:Type) (n:Nat):=Fin n→Nat→E
abbrev Labels (n:Nat):=Equiv.Perm (Fin n)
variable {W:Eliminate.Matrix E c n} {A B:Table E n} {σ:Labels n} {h:c≤n}
def action (B:Table E n) (x:Fin c→E) (i:Fin n):E :=
  ∑ a:Fin c,B i (76+a.val) * x a
def inverseRow (_h:c≤n) (B:Table E n) (i:Fin n) (x:Fin c→E):E :=
  ∑ a:Fin c,B i (82+a.val) * x a
def selected (h:c≤n) (σ:Labels n) (x:Fin n→E) (a:Fin c):=x (σ (Fin.castLE h a))
structure Valid (h:c≤n) (W:Eliminate.Matrix E c n) (A:Table E n) (j:Nat)
    (σ:Labels n) (B:Table E n):Prop where
  identity : ∀ a:Fin c,a.val < j → ∀ i,B i (76+a.val)=if i.val=a.val then 1 else 0
  unused : ∀ a:Fin c,j≤a.val → ∀ i,B i (82+a.val)=0
  witness : ∀ x:Fin c→E,(∀ i,i.val < j→action B x i=0) →
    ∀ i,W x (σ i)=action B x i
  basis : ∀ i:Fin n,i.val < j→σ i∈Eliminate.basisSet W
  residual : ∀ i:Fin n,∀ k,k < 82 →
    B i k=(if i.val < j then 0 else A (σ i) k) +
      inverseRow h B i (selected h σ (fun b => A b k))
theorem initial (h:c≤n) (W:Eliminate.Matrix E c n) (A:Table E n)
    (hw : ∀ x i,W x i=action A x i)
    (hz : ∀ a:Fin c,∀ i,A i (82+a.val)=0) :
    Valid h W A 0 (Equiv.refl _) A:=by
  refine ⟨fun _ h => (by lia),fun a _ => hz a,fun x _ i => hw x i,fun _ h => (by lia),?_⟩
  intro i k hk
  simp [inverseRow,hz]
theorem Valid.permute (hv:Valid h W A j σ B) (τ:Labels n)
    (hf : ∀ i:Fin n,i.val < j→τ i=i) :
    Valid h W A j (τ.trans σ) (fun i => B (τ i)):=by
  have he (i:Fin n):(τ i).val < j↔i.val < j:=by
    refine ⟨fun h' => ?_,fun h' => by rwa [hf i h']⟩
    have:=τ.injective (hf (τ i) h')
    rwa [← this]
  refine ⟨?_,fun a ha i => hv.unused a ha (τ i),?_,?_,?_⟩
  · intro a ha i
    have hz:(τ i).val=a.val↔i.val=a.val:=by
      refine ⟨fun h' => ?_,fun h' => by rwa [hf i (by lia)]⟩
      rwa [hf i ((he i).mp (by lia))] at h'
    simp only [hv.identity a ha,hz]
  · intro x hx i
    apply hv.witness x _ (τ i)
    intro u hu
    have ha:action B x (τ u)=0:=hx u hu
    rwa [hf u hu] at ha
  · intro i hi
    exact hv.basis _ ((he i).mpr hi)
  · intro i k hk
    simp only [hv.residual _ _ hk,he]
    simp only [Equiv.trans_apply,add_right_inj,inverseRow,selected]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha:a.val < j
    · rw [hf (Fin.castLE h a) ha]
    · rw [hv.unused a (by lia),zero_mul,zero_mul]
def tester (h:c≤n) (B:Table E n) (t:Fin c) (a:Fin c):E :=
  (if a=t then 1 else 0) - if a.val < t.val then B (Fin.castLE h a) (76+t.val) else 0
theorem Valid.test {t:Fin c} (hv:Valid h W A t.val σ B) (i:Fin n) :
    action B (tester h B t) i=if i.val < t.val then 0 else B i (76+t.val):=by
  simp only [action,tester,mul_sub,Finset.sum_sub_distrib,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases hi:i.val < t.val
  · let a:Fin c:=⟨i.val,hi.trans t.isLt⟩
    rw [ite_eq_left hi,sub_eq_zero,Finset.sum_eq_single a]
    · rw [ite_eq_left (by exact hi:a.val < t.val),hv.identity a hi,ite_eq_left rfl,one_mul];rfl
    · intro b _ hb
      split
      · rename_i h'
        rw [hv.identity b h',ite_eq_right (fun e => hb (Fin.ext e.symm)),zero_mul]
      · rfl
    · simp
  · rw [ite_eq_right hi,Finset.sum_eq_zero,sub_zero]
    intro b _
    split
    · rename_i h'
      rw [hv.identity b h',ite_eq_right (by omega),zero_mul]
    · rfl
theorem Valid.test_original {t:Fin c} (hv:Valid h W A t.val σ B) (i:Fin n) :
    W (tester h B t) (σ i)=if i.val < t.val then 0 else B i (76+t.val) :=
  (hv.witness _ (fun j hj => (hv.test j).trans (ite_eq_left hj)) i).trans (hv.test i)
theorem Valid.exists_pivot {t:Fin c} (hv:Valid h W A t.val σ B) (hinj:Function.Injective W) :
    ∃ i:Fin n,t.val≤ i.val∧B i (76+t.val)≠0:=by
  by_contra! h'
  have he:W (tester h B t)=W 0:=by
    rw [map_zero]
    funext k
    obtain ⟨i,rfl⟩:=σ.surjective k
    rw [hv.test_original];split
    · rfl
    · exact h' i (by omega)
  have:=congrFun (hinj he) t
  simp [tester] at this
theorem Valid.pivot_mem {t:Fin c} (hv:Valid h W A t.val σ B) (p:Fin n)
    (hp:t.val≤p.val) (hne:B p (76+t.val)≠0)
    (hmin : ∀ i:Fin n,t.val≤ i.val→B i (76+t.val)≠0→σ p≤σ i) :
    σ p∈Eliminate.basisSet W:=by
  rw [Eliminate.basisSet_iff]
  refine ⟨tester h B t,?_,by rw [hv.test_original,ite_eq_right (by omega)];exact hne⟩
  intro k hk
  obtain ⟨i,rfl⟩:=σ.surjective k
  rw [hv.test_original];split
  · rfl
  · exact Classical.byContradiction fun e => (not_le_of_gt hk) (hmin i (by omega) e)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyModel
section SourceV15RestoreTinyClear
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open Quad Eliminate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
variable {E:Type} [Field E] [DecidableEq E] [CharP E 2] {n c j:Nat}
variable {W:Eliminate.Matrix E c n} {A B:Table E n} {σ:Labels n} {h:c≤n} {t:Fin c}
def gain (h:c≤n) (B:Table E n) (t:Fin c) (i:Fin n):E :=
  (if i=Fin.castLE h t then 1 else B i (76+t.val)) * (B (Fin.castLE h t) (76+t.val))⁻¹
def next (h:c≤n) (B:Table E n) (t:Fin c) (i:Fin n) (k:Nat):E :=
  (if i=Fin.castLE h t then 0 else B i k) +
    gain h B t i * (B (Fin.castLE h t) k + if k=82+t.val then 1 else 0)
omit [DecidableEq E] [CharP E 2] in
theorem next_before (h:c≤n) (B:Table E n) (t:Fin c) (i:Fin n) (k:Nat) (hk:k < 82) :
    next h B t i k=(if i=Fin.castLE h t then 0 else B i k) +
      gain h B t i * B (Fin.castLE h t) k:=by
  rw [next,ite_eq_right (by exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)):k≠82+t.val),add_zero]
omit [DecidableEq E] [CharP E 2] in
theorem next_inverse (h:c≤n) (B:Table E n) (t:Fin c) (i:Fin n) (x:Fin c→E) :
    inverseRow h (next h B t) i x =
     (if i=Fin.castLE h t then 0 else inverseRow h B i x) +
      gain h B t i * (inverseRow h B (Fin.castLE h t) x + x t):=by
  simp only [inverseRow,next,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  have eq (a:Fin c):(82+a.val=82+t.val)↔a=t:=by simp [Fin.ext_iff]
  simp only [eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  split <;> simp
omit [DecidableEq E] [CharP E 2] in
theorem next_action (hc:c≤6) (h:c≤n) (B:Table E n) (t:Fin c)
    (i:Fin n) (x:Fin c→E) :
    action (next h B t) x i=(if i=Fin.castLE h t then 0 else action B x i) +
      gain h B t i * action B x (Fin.castLE h t):=by
  simp (disch:=first | decide | omega) only [action,next_before,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  split <;> simp_all
omit [CharP E 2] in
theorem Valid.next_witness (hv:Valid h W A t.val σ B) (hc:c≤6)
    (hn:B (Fin.castLE h t) (76+t.val)≠0)
    (x:Fin c→E) (hx : ∀ i:Fin n,i.val < t.val+1→action (next h B t) x i=0) :
    ∀ i:Fin n,W x (σ i)=action (next h B t) x i:=by
  have hp:=hx (Fin.castLE h t) (Nat.lt_succ_self _)
  rw [next_action hc,ite_eq_left rfl,zero_add,gain,ite_eq_left rfl,one_mul] at hp
  have he:=(mul_eq_zero.mp hp).resolve_left (inv_ne_zero hn)
  have eq (i:Fin n):action (next h B t) x i=action B x i:=by
    rw [next_action hc,he,mul_zero,add_zero]
    split
    · rename_i h';rw [h',he]
    · rfl
  intro i
  rw [eq]
  exact hv.witness _ (fun b hb => (eq b).symm.trans (hx b (Nat.lt_of_lt_of_le hb (Nat.le_add_right _ _)))) i
theorem Valid.next_identity (hv:Valid h W A t.val σ B) (hc:c≤6)
    (hn:B (Fin.castLE h t) (76+t.val)≠0)
    (a:Fin c) (ha:a.val < t.val + 1) (i:Fin n) :
    next h B t i (76+a.val)=if i.val=a.val then 1 else 0:=by
  rw [next_before _ _ _ _ _ (by lia)]
  by_cases hat:a=t
  · subst a
    by_cases hi:i=Fin.castLE h t
    · subst i
      rw [ite_eq_left rfl,zero_add,gain,ite_eq_left rfl,one_mul,inv_mul_cancel₀ hn,ite_eq_left (show (Fin.castLE h t).val=t.val by rfl)]
    · rw [ite_eq_right hi,gain,ite_eq_right hi,mul_assoc,inv_mul_cancel₀ hn,mul_one,
        CharTwo.add_self_eq_zero,ite_eq_right (show i.val≠t.val from fun e => hi (Fin.ext e))]
  · have hs:a.val < t.val:=by lia
    rw [hv.identity a hs,hv.identity a hs,ite_eq_right (show (Fin.castLE h t).val≠a.val from ne_of_gt hs),mul_zero,add_zero]
    split
    · rename_i he
      subst i
      rw [ite_eq_right (show (Fin.castLE h t).val≠a.val from ne_of_gt hs)]
    · rfl
omit [CharP E 2] in
theorem Valid.next_residual (hv:Valid h W A t.val σ B) (i:Fin n) (k:Nat) (hk:k < 82) :
    next h B t i k=(if i.val < t.val+1 then 0 else A (σ i) k) +
      inverseRow h (next h B t) i (selected h σ fun b => A b k):=by
  rw [next_before _ _ _ _ _ hk,next_inverse,hv.residual i _ hk,hv.residual (Fin.castLE h t) _ hk,
    ite_eq_right (show ¬(Fin.castLE h t).val < t.val from lt_irrefl _)]
  simp only [selected]
  by_cases he:i=Fin.castLE h t
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left (show (Fin.castLE h t).val < t.val + 1 from Nat.lt_succ_self _)]
    ring
  · have hne:i.val≠t.val:=fun e => he (Fin.ext e)
    simp only [ite_eq_right he,show i.val < t.val + 1↔i.val < t.val by lia]
    ring
theorem Valid.next_valid (hv:Valid h W A t.val σ B) (hc:c≤6)
    (hn:B (Fin.castLE h t) (76+t.val)≠0)
    (hm:σ (Fin.castLE h t)∈Eliminate.basisSet W) :
    Valid h W A (t.val+1) σ (next h B t):=by
  refine ⟨hv.next_identity hc hn,?_,hv.next_witness hc hn,?_,hv.next_residual⟩
  · intro a ha i
    simp only [next,hv.unused a (by lia),ite_self,ite_eq_right (by lia:82+a.val≠82+t.val),
      add_zero,mul_zero]
  · intro i hi
    by_cases he:i.val=t.val
    · rwa [show i=Fin.castLE h t from Fin.ext he]
    · exact hv.basis _ (by lia)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyClear
section SourceV15RestoreTinySolved
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open Quad Eliminate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 6000
variable {E:Type} [Field E] [DecidableEq E] [CharP E 2] {n c j:Nat}
variable {W:Eliminate.Matrix E c n} {A B:Table E n} {σ:Labels n} {h:c≤n} {t:Fin c}
def Chooses (σ:Labels n) (B:Table E n) (j:Nat) (p:Fin n):Prop :=
  j≤p.val∧B p (76+j)≠0 ∧
    ∀ i:Fin n,j≤ i.val→B i (76+j)≠0→σ p≤σ i
def swap (h:c≤n) (t:Fin c) (p:Fin n):=Equiv.swap (Fin.castLE h t) p
theorem Valid.pivot (hv:Valid h W A t.val σ B) (hc:c≤6)
    {p:Fin n} (hp:Chooses σ B t.val p) :
    Valid h W A (t.val+1) ((swap h t p).trans σ)
      (next h (fun i => B (swap h t p i)) t):=by
  have h0 : ∀ i:Fin n,i.val < t.val→swap h t p i=i:=by
    intro i hi
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => hi.ne (congrArg Fin.val e)) (by have:=hp.1;lia)
  apply (hv.permute (swap h t p) h0).next_valid hc
  · simpa only [swap,Equiv.swap_apply_left] using hp.2.1
  · simpa only [Equiv.trans_apply,swap,Equiv.swap_apply_left] using
      hv.pivot_mem p hp.1 hp.2.1 hp.2.2
omit [CharP E 2] in
theorem Valid.solved_rows (hv:Valid h W A c σ B) (i:Fin c) (k:Nat) (hk:k < 82) :
    B (Fin.castLE h i) k=inverseRow h B (Fin.castLE h i) (selected h σ fun b => A b k):=by
  rw [hv.residual _ _ hk,ite_eq_left (show (Fin.castLE h i).val < c from i.isLt),zero_add]
omit [CharP E 2] in
theorem Valid.left_inv (hv:Valid h W A c σ B)
    (hc:c≤6) (hw : ∀ x i,W x i=action A x i) (x:Fin c→E) (i:Fin c) :
    inverseRow h B (Fin.castLE h i) (selected h σ (W x))=x i:=by
  have act:action B x (Fin.castLE h i)=x i:=by
    unfold action
    simp only [fun a:Fin c => hv.identity a a.isLt,Fin.val_castLE,← Fin.ext_iff]
    simp
  have hu : ∀ b,selected h σ (W x) b=action A x (σ (Fin.castLE h b)):=fun _ => hw x _
  suffices inverseRow h B (Fin.castLE h i) (selected h σ (W x)) =
      action B x (Fin.castLE h i) by exact this.trans act
  simp only [inverseRow,hu,action,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [hv.solved_rows _ _ (by lia),inverseRow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  exact (mul_assoc ..).symm
def rowEmb (h:c≤n) (σ:Labels n):Fin c ↪ Fin n :=
  ⟨fun i => σ (Fin.castLE h i),fun i j e => Fin.ext (congrArg (Fin.val (n:=n)) (σ.injective e))⟩
omit [CharP E 2] in
theorem Valid.basis_eq (hv:Valid h W A c σ B) :
    Finset.univ.map (rowEmb h σ)=Eliminate.basisSet W:=by
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp hb
    exact hv.basis (Fin.castLE h a) a.isLt
  · rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
    exact Eliminate.pivots_size _
def minor (h:c≤n) (σ:Labels n) (W:Eliminate.Matrix E c n):Eliminate.Matrix E c c :=
  LinearMap.pi fun i => (LinearMap.proj (rowEmb h σ i)).comp W
variable [Fintype E]
omit [CharP E 2] in
theorem Valid.bijective (hv:Valid h W A c σ B) (hc:c≤6)
    (hw : ∀ x i,W x i=action A x i) :
    Function.Bijective (minor h σ W):=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro x y he
  funext i
  change selected h σ (W x)=selected h σ (W y) at he
  exact (hv.left_inv hc hw x i).symm.trans (by rw [he,hv.left_inv hc hw])
omit [CharP E 2] in
def pivot (hv:Valid h W A c σ B) (hc:c≤6)
    (hw : ∀ x i,W x i=action A x i):Vec E c ≃ₗ[E] Vec E c :=
  LinearEquiv.ofBijective _ (hv.bijective hc hw)
omit [CharP E 2] in
theorem pivot_inverse (hv:Valid h W A c σ B) (hc:c≤6)
    (hw : ∀ x i,W x i=action A x i) (z:Fin c→E) (i:Fin c) :
    (pivot hv hc hw).symm z i=inverseRow h B (Fin.castLE h i) z:=by
  let P:=pivot hv hc hw
  have he:selected h σ (W (P.symm z))=z:=P.apply_symm_apply z
  exact (hv.left_inv hc hw (P.symm z) i).symm.trans (by rw [he])
omit [CharP E 2] in
def asPanel {k:Nat} (hv:Valid h W A c σ B) (hc:c≤6)
    (hw : ∀ x i,W x i=action A x i)
    (L U:Vec E k ≃ₗ[E] Vec E k) (D:Vec E c →ₗ[E] Vec E k) (T:Vec E k →ₗ[E] Vec E c)
    (R:Vec E k →ₗ[E] Vec E n) (hT : ∀ a,T (D a)=a)
    (hR : ∀ a,R (U.symm (L.symm (D a)))=W a):Panel E k c where
  lower:=L
  upper:=U
  dummy:=D
  take:=T
  held:=LinearMap.pi fun i => (LinearMap.proj (rowEmb h σ i)).comp R
  pivot:=pivot hv hc hw
  inserts:=hT
  pivot_eq:=fun a => funext fun i => congrFun (hR a) (rowEmb h σ i)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinySolved
section SourceHybridDecoderInverse
namespace Lvm6.Hybrid.Decoder.Walk.Dense
open RecursionFast Lvm.X Quad.Tasks.Inner.Physical Quad.Tasks.OuterSetup.Geometry.EC Binary
set_option maxRecDepth 6000
set_option maxHeartbeats 800000
def mul32 (a b:Word):=reduce32 (rawMul a b)
def power32 (a:Word):Nat→Word
| 0 => a
| n+1 => let y:=power32 a n; mul32 (mul32 y y) a
def inv32 (a:Word):=let y:=power32 a 30; mul32 y y
noncomputable section
theorem power_correct {a:Word} (ha:a.toNat < 2^32) (n:Nat) :
    (power32 a n).toNat < 2^32∧eval32 (power32 a n)=eval32 a ^ (2^(n+1)-1:Nat):=by
  induction n with
  | zero => exact ⟨ha,by rw [power32,show (2^(0+1)-1:Nat)=1 by decide,pow_one]⟩
  | succ n ih =>
    obtain ⟨hw,hv⟩:=mul_correct ih.1 ih.1
    obtain ⟨hz,he⟩:=mul_correct hw ha
    refine ⟨hz,he.trans ?_⟩
    rw [hv,ih.2,←pow_add,←pow_succ]
    have h:0 < 2^(n+1):=Nat.pow_pos (by decide)
    rw [show (2^(n+1)-1+(2^(n+1)-1)+1:Nat)=2^(n+1+1)-1 by
          rw [pow_succ 2 (n+1)];lia]
theorem inv_correct {a:Word} (ha:a.toNat < 2^32) :
    (inv32 a).toNat < 2^32∧eval32 (inv32 a)=(eval32 a)⁻¹:=by
  obtain ⟨hw,hv⟩:=power_correct ha 30
  obtain ⟨hb,he⟩:=mul_correct hw hw
  refine ⟨hb,he.trans ?_⟩
  rw [hv,←pow_add,show (2^(30+1)-1+(2^(30+1)-1):Nat)=2^32-2 by decide]
  have heq:eval32 a ^ (2^32:Nat)=eval32 a:=(lift ⟨a.toNat,ha⟩).property
  by_cases hz:eval32 a=0
  · rw [hz,inv_zero,zero_pow (by decide)]
  apply mul_right_cancel₀ hz
  rw [inv_mul_cancel₀ hz,←pow_succ]
  apply mul_right_cancel₀ hz
  rw [←pow_succ,one_mul]
  exact heq
theorem eval32_injective {a b:Word} (ha:a.toNat < 2^32) (hb:b.toNat < 2^32)
    (h:eval32 a=eval32 b):a=b:=by
  have h:(⟨a.toNat,ha⟩:Fin (2^32))=⟨b.toNat,hb⟩:=lift_injective h
  exact BitVec.eq_of_toNat_eq (congrArg (fun x:Fin (2^32) => x.val) h)
theorem eval32_zero:eval32 0=0:=by
  have h:=eval32_xor 0 0
  rw [BitVec.xor_self] at h
  exact add_left_cancel (a:=eval32 0) (by rw [add_zero];exact h.symm)
theorem eval32_eq_zero {a:Word} (ha:a.toNat < 2^32) :
    eval32 a=0↔a=0 :=
  ⟨fun h => eval32_injective ha (by decide) (h.trans eval32_zero.symm),
    fun h => h ▸ eval32_zero⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense
end SourceHybridDecoderInverse
section SourceV15RestoreTinyMachine
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
structure Ready (M:Mem):Prop where
  inv:Inv M
  size:2^34≤M.size
  one:rd M 3006=1
  r31:rd M 3007=31
  r33:rd M 3008=33
  m1:rd M 3009=0x1a7bf2cb9
  m2:rd M 3010=0x1d5971e68
  zero:rd M 3015=0
  rot:rd M 3016=32
  mask:rd M 3017=0xffffffff
  five:rd M 5205=5
def frozen (i:Nat):=3006≤ i∧i≤3017∨i=5205
theorem Ready.move (h:Ready M) (hi:Inv N) (hs:N.size=M.size)
    (he : ∀ i,frozen i→ rd N i=rd M i):Ready N :=
  ⟨hi,hs.symm ▸ h.size,(he _ (by unfold frozen;decide)).trans h.one,
    (he _ (by unfold frozen;decide)).trans h.r31,(he _ (by unfold frozen;decide)).trans h.r33,
    (he _ (by unfold frozen;decide)).trans h.m1,(he _ (by unfold frozen;decide)).trans h.m2,
    (he _ (by unfold frozen;decide)).trans h.zero,(he _ (by unfold frozen;decide)).trans h.rot,
    (he _ (by unfold frozen;decide)).trans h.mask,(he _ (by unfold frozen;decide)).trans h.five⟩
theorem Ready.block (h:Ready M) {ps:List Prim} (hp : ∀ p∈ps,4 < p.dst ∧ ¬frozen p.dst) :
    Ready (runPrims ps M) :=
  h.move (inv_runPrims (fun p e => (hp p e).1.le) h.inv) (size_runPrims ..)
    fun i hi => rd_runPrims_of_not_writes (fun p e eq => (hp p e).2 (eq.symm ▸ hi)) _
theorem Ready.set (h:Ready M) (hd:4 < d) (hf : ¬frozen d) {v:Word} :
    Ready (M.setIfInBounds d v) :=
  h.move (inv_of_frame h.inv (size_set ..) fun i hi => rd_set_ne (Nat.ne_of_gt (Nat.lt_trans hi hd)))
    (size_set ..) fun i hi => rd_set_ne (fun e => hf (e.symm ▸ hi))
def Pres (M N:Mem) := ∀ i,256≤ i→ rd N i=rd M i
theorem run_loop (I:Array Word) (op:Op) (P:Nat→Mem→Prop)
    (h:Ready s.M) (hc:200≤c) (hc':c < 230) (ha:256≤a) (hn:n≤k)
    (hk:k < 2^64) (he:rd s.M a=toWord n) (h0:P 0 s.M)
    (hm : ∀ j M N,P j M→Pres M N→P j N)
    (hf : ∀ (j:Nat) (s:St),j < n→Ready s.M→P j s.M →
      Ready (semXIR I op.ir s).M∧P (j+1) (semXIR I op.ir s).M) :
    Ready (semXIR I (Op.repeatK c a k op).ir s).M∧P n (semXIR I (Op.repeatK c a k op).ir s).M:=by
  have hv:=count_limit (k:=k) (c:=c) I op.ir (fun j s => Ready s.M∧P j s.M) s h.inv
    (Bounds.below hc) (by unfold regs;exact Nat.lt_trans hc' (by decide)) (by lia) (Bounds.above ha) he (hn.trans_lt hk) hk
    ⟨h.move (inv_entryK h.inv (Bounds.below hc)) (size_entryK ..)
      (fun i hi => entryK_frame _ (by unfold frozen at hi;lia) (by unfold frozen at hi;unfold cTmp;lia)),
      hm _ _ _ h0 (fun i hi => entryK_frame _ (by lia) (by unfold cTmp;exact Bounds.apart hi))⟩
    (by
      intro j t hj hp
      obtain ⟨g,l⟩:=hf _ _ (hj.trans_le (min_le_left ..)) hp.1 hp.2
      exact ⟨g.set (Bounds.below hc) (by unfold frozen;lia),hm _ _ _ l (fun i hi => rd_decS (by lia) _)⟩)
  rw [min_eq_left hn] at hv
  exact hv
theorem write (h:Ready M) (ha:256≤a) (hb:256≤b)
    (hr:rd M a=toWord i) (hi:65536≤ i) (hi':i < 2^34) :
    Ready (storeM M a b)∧rd (storeM M a b) i=rd M b ∧
      ∀ j,256≤j→j≠i→ rd (storeM M a b) j=rd M j:=by
  have e (j) (hne:j≠4):=rd_storeM (v:=b) h.inv hr (by unfold regs;exact Nat.le_trans (by decide) hi)
    (Nat.lt_trans hi' (by decide)) (hi'.trans_le h.size) (by unfold cTmp;exact Bounds.above ha) (by unfold cTmp;exact Bounds.above hb) (i:=j) hne
  refine ⟨h.move (inv_of_frame h.inv (size_storeM ..) ?_) (size_storeM ..) ?_,
    (e i (Bounds.above hi)).trans (ite_eq_left rfl),?_⟩
  · intro j hl; exact (e j (Nat.ne_of_lt hl)).trans (ite_eq_right (by lia))
  · intro j hl;unfold frozen at hl
    exact (e j (by lia)).trans (ite_eq_right (by lia))
  · intro j hl hne;exact (e j (Bounds.above hl)).trans (ite_eq_right hne)
def shift (k:Nat):=toWord (32 * (k%2))
def read (k:Nat) (x:Word):=half x (k%2)
def high (k:Nat) (x:Word):=XOp.shl.eval x (shift k)
theorem read_shr (k:Nat) (x:Word) :
    XOp.and.eval (XOp.shr.eval x (shift k)) 0xffffffff=read k x:=by
  unfold shift read
  rcases (show k%2=0∨k%2=1 by lia) with h|h <;> rw [h] <;> rfl
theorem shift_next (k:Nat):shift k ^^^ 32=shift (k+1):=by
  unfold shift
  rcases (show k%2=0∨k%2=1 by lia) with h|h
  · rw [h,show (k+1)%2=1 by lia];decide
  · rw [h,show (k+1)%2=0 by lia];decide
theorem shift_inc (k:Nat):XOp.shr.eval (shift k) 5=toWord (k%2):=by
  unfold shift
  rcases (show k%2=0∨k%2=1 by lia) with h|h <;> rw [h] <;> decide
theorem incr (a k:Nat) :
    toWord (a+k/2) + XOp.shr.eval (shift k) 5=toWord (a+(k+1)/2):=by
  rw [shift_inc,toWord_add];congr 1;lia
theorem half_high' {z:Word} (hz:z.toNat < 2^32) (i j:Nat) :
    read i (high j z)=if i%2=j%2 then z else 0:=by
  unfold read high shift
  rcases (show i%2=0∨i%2=1 by lia) with e|e <;>
    rcases (show j%2=0∨j%2=1 by lia) with g|g <;> rw [e,g]
  · change half (z <<< (0:Nat)) 0=_
    simpa using (half_low z hz).1
  · exact (half_high z hz).1
  · change half (z <<< (0:Nat)) 1=_
    simpa using (half_low z hz).2
  · exact (half_high z hz).2
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyMachine
section SourceV15RestoreTinyHeads
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
def headScale:Op := .seq (.load 6064 6061) (.block [
  .op .shr 6065 6064 6063,.op .and 6065 6065 3017,.op .clmul 6062 6072 6065,
  .op .shr 6066 6062 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,
  .op .clmul 6066 6066 3009,.op .xor 6062 6062 6066,.op .xor 6068 6062 6065,
  .op .shl 6068 6068 6063,.op .xor 6064 6064 6068])
def headAdd:Op := .seq (.seq (.load 6065 6060) (.seq (.block [
  .op .shr 6065 6065 6063,.op .and 6065 6065 3017,.op .clmul 6067 6062 6065,
  .op .shr 6066 6067 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,
  .op .clmul 6066 6066 3009,.op .xor 6067 6067 6066,.op .shl 6068 6067 6063])
   (.load 6069 6061))) (.block [.op .xor 6069 6069 6068])
def adjust (f:Bool) (j:Nat) (u x y:Word) :=
  x ^^^ high j (if f then mul32 u (read j y) else mul32 u (read j x) ^^^ read j x)
theorem adjust_same (f:Bool) (j:Nat) (u x y:Word) (hu:u.toNat < 2^32) :
    eval32 (read j (adjust f j u x y)) =
      if f then eval32 (read j x) + eval32 u * eval32 (read j y)
      else eval32 u * eval32 (read j x):=by
  have hx:(read j x).toNat < 2^32:=half_lt _ _
  have hy:(read j y).toNat < 2^32:=half_lt _ _
  have hz:(mul32 u (read j x) ^^^ read j x).toNat < 2^32:=by
    rw [BitVec.toNat_xor];exact Nat.xor_lt_two_pow (mul_correct hu hx).1 hx
  have hk (v w:Word):read j (v ^^^ w)=read j v ^^^ read j w:=half_xor _ _ _
  rw [adjust,hk]
  cases f
  · rw [ite_eq_right (by decide),half_high' hz,ite_eq_left rfl,eval32_xor,eval32_xor,
      mul32,(mul_correct hu hx).2,add_comm _ (eval32 (read j x)),←add_assoc,CharTwo.add_self_eq_zero,
      zero_add,ite_eq_right (by decide)]
  · rw [ite_eq_left rfl,half_high' (z:=mul32 u (read j y)) (mul_correct hu hy).1,ite_eq_left rfl,eval32_xor,
      mul32,(mul_correct hu hy).2,ite_eq_left rfl]
theorem adjust_other (f:Bool) (i j:Nat) (u x y:Word) (hu:u.toNat < 2^32) (hne:i%2≠j%2) :
    read i (adjust f j u x y)=read i x:=by
  have hz:(if f then mul32 u (read j y) else mul32 u (read j x) ^^^ read j x).toNat < 2^32:=by
    split
    · exact (mul_correct hu (half_lt _ _)).1
    · rw [BitVec.toNat_xor]
      exact Nat.xor_lt_two_pow (mul_correct hu (half_lt _ _)).1 (half_lt _ _)
  rw [adjust,show ∀ v w,read i (v ^^^ w)=read i v ^^^ read i w from fun _ _ => half_xor ..,
    half_high' hz,ite_eq_right hne]
  exact BitVec.xor_zero
def Protect (i:Nat):=256≤ i∧(i < 6064∨6069 < i)
private theorem lane_outside {lo hi i j:Nat} (h:i < lo∨hi < i) (hl:lo≤j) (hh:j≤hi) : j≠i:=
  h.elim (fun a => (a.trans_le hl).ne') (fun b => (Nat.lt_of_le_of_lt hh b).ne)
private theorem scale_away {i j:Nat} (h:i < 6062∨i=6063∨6068 < i)
    (hl:6062≤j) (hh:j≤6068) (hn:j≠6063) : j≠i:=by
  rcases h with l|rfl|r
  · exact (l.trans_le hl).ne'
  · exact hn
  · exact (Nat.lt_of_le_of_lt hh r).ne
private theorem trail_away {i j d:Nat} (h:(256 ≤ i∧(i < 6060∨6073 < i∨i=6072))∨i=d)
    (hl:6060≤j) (hh:j≤6073) (hs:j≠6072) (hd:j≠d) : j≠i:=by
  rcases h with ⟨_,l|r|rfl⟩|rfl
  · exact (l.trans_le hl).ne'
  · exact (Nat.lt_of_le_of_lt hh r).ne
  · exact hs
  · exact hd
theorem head_scale (h:Ready s.M) (ha:rd s.M 6061=toWord a)
    (hsize:a < 2^34) (hj:rd s.M 6063=shift j) :
    let N:=(semXIR I headScale.ir s).M
    Ready N∧rd N 6064=adjust false j (rd s.M 6072) (rd s.M a) (rd s.M a) ∧
      ∀ i,256≤ i→(i < 6062∨i=6063∨6068 < i)→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [headScale,Op.ir,semXIR]
  refine ⟨?_,?_,?_⟩
  · apply Ready.block (h.set (by decide) (by unfold frozen;decide))
    simp +decide [Prim.dst,frozen]
  · simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.r31,h.r33,h.m1,h.m2,h.mask,ha,
       toNat_toWord (by exact Nat.lt_trans hsize (by decide):a < 2^64),hj,read_shr]
    rfl
  · intro i hi hne
    simp (disch:=first | decide | apply scale_away hne <;> decide | omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem head_add (h:Ready s.M) (ha:rd s.M 6061=toWord a) (hb:rd s.M 6060=toWord b)
    (hsize:a < 2^34) (hsize':b < 2^34) (hl:65536≤a)
    (hj:rd s.M 6063=shift j) :
    let N:=(semXIR I headAdd.ir s).M
    Ready N∧rd N 6069=adjust true j (rd s.M 6062) (rd s.M a) (rd s.M b) ∧
      ∀ i,256≤ i→(i < 6065∨6069 < i)→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [headAdd,Op.ir,semXIR]
  refine ⟨?_,?_,?_⟩
  · apply Ready.block
    · apply Ready.set
      · apply Ready.block (h.set (by decide) (by unfold frozen;decide))
        simp +decide [Prim.dst,frozen]
      · decide
      · unfold frozen;decide
    · simp +decide [Prim.dst,frozen]
  · simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,h.r31,h.r33,h.m1,h.m2,h.mask,ha,hb,
       toNat_toWord (by exact Nat.lt_trans hsize (by decide):a < 2^64),toNat_toWord (by exact Nat.lt_trans hsize' (by decide):b < 2^64),hj,read_shr]
    rfl
  · intro i hi hne
    simp (disch:=first | decide | apply lane_outside hne <;> decide | omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyHeads
section SourceV15RestoreTinyLanes
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
def trail (f:Bool):List Prim:=if f then
  [.op .shr 6070 6063 5205,.op .add 6060 6060 6070,.op .add 6061 6061 6070,
   .op .xor 6063 6063 3016,.op .sub 6073 6073 3006]
 else
  [.op .shr 6070 6063 5205,.op .add 6061 6061 6070,
   .op .xor 6063 6063 3016,.op .sub 6073 6073 3006]
def opLane (f:Bool):=if f then Dual.z8 else Dual.z7
def valReg (f:Bool):=if f then 6062 else 6072
def writeReg (f:Bool):=if f then 6069 else 6064
def head (f:Bool):=if f then headAdd else headScale
theorem op_lane (f:Bool) (I:Array Word) (s:St) :
    (semXIR I (opLane f).ir s).M =
      runPrims (trail f) (storeM (semXIR I (head f).ir s).M 6061 (writeReg f)):=by
  cases f <;> simp only [opLane,Dual.z7,Dual.z8,head,headScale,headAdd,trail,writeReg,Bool.false_eq_true,ite_false,ite_true,Op.ir,semXIR]
def away (i:Nat):=256≤ i∧(i < 6060∨6073 < i∨i=6072)
theorem trail_spec (h:Ready M) (f:Bool) (ha:rd M 6061=toWord (a+j/2))
    (hb:f=true→ rd M 6060=toWord (b+j/2)) (hj:rd M 6063=shift j) :
    let N:=runPrims (trail f) M
    Ready N∧rd N 6061=toWord (a+(j+1)/2) ∧
      (f=true→ rd N 6060=toWord (b+(j+1)/2))∧rd N 6063=shift (j+1) ∧
      ∀ i,(away i∨i=valReg f)→ rd N i=rd M i:=by
  have hs:=h.size
  cases f
  · refine ⟨h.block (by simp +decide [trail,Prim.dst,frozen]),?_,fun h => by contradiction,?_,?_⟩
    · simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
        [trail,Bool.false_eq_true,ite_false,runPrims_cons,runPrims_nil,Prim.run,
         rd_set_self,rd_set_ne,hj,h.five,ha]
      exact incr _ _
    · simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
        [trail,Bool.false_eq_true,ite_false,runPrims_cons,runPrims_nil,Prim.run,
         rd_set_self,rd_set_ne,hj,h.rot]
      exact shift_next _
    · intro i hi; simp only [away,valReg,Bool.false_eq_true,ite_false] at hi
      simp (disch:=first | decide | (apply trail_away hi <;> decide) | omega) only [trail,Bool.false_eq_true,ite_false,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  · refine ⟨h.block (by simp +decide [trail,Prim.dst,frozen]),?_,?_,?_,?_⟩
    · simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
        [trail,ite_true,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hj,h.five,ha]
      exact incr _ _
    · intro _
      simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
        [trail,ite_true,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hj,h.five,hb rfl]
      exact incr _ _
    · simp (disch:=first | decide | ((try simp only [size_set]);exact Bounds.below hs (by decide)) | omega) only
        [trail,ite_true,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hj,h.rot]
      exact shift_next _
    · intro i hi; simp only [away,valReg,ite_true] at hi
      simp (disch:=first | decide | (apply trail_away hi <;> decide) | omega) only [trail,ite_true,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
variable {f:Bool} {z:Word}
def laneReg (f:Bool) (M:Mem) (a b j:Nat) (z:Word) :=
   rd M 6061=toWord (a+j/2)∧(f=true→ rd M 6060=toWord (b+j/2)) ∧
    rd M 6063=shift j∧rd M (valReg f)=z
attribute [local irreducible] semXIR
theorem lane_head (h:Ready s.M) (hr:laneReg f s.M a b j z)
    (ha:65536≤a+j/2) (ha':a+j/2 < 2^34)
    (hb:f=true→b+j/2 < 2^34) :
    let N:=(semXIR I (head f).ir s).M
    Ready N∧laneReg f N a b j z ∧
    rd N (writeReg f)=adjust f j z (rd s.M (a+j/2)) (rd s.M (b+j/2)) ∧
      ∀ i,away i→ rd N i=rd s.M i:=by
  cases f
  all_goals simp only [head,writeReg,Bool.false_eq_true,ite_false,ite_true]
  · obtain ⟨g,r,k⟩:=head_scale (I:=I) h hr.1 ha' hr.2.2.1
    refine ⟨g,⟨(k _ (by decide) (by decide)).trans hr.1,fun e => False.elim (Bool.false_ne_true e),
      (k _ (by decide) (by decide)).trans hr.2.2.1,(k 6072 (by decide) (by decide)).trans hr.2.2.2⟩,?_,
      fun i hi => k _ hi.1 (by unfold away at hi;lia)⟩
    rw [← hr.2.2.2]
    simpa only [valReg,adjust,Bool.false_eq_true,ite_false] using r
  · obtain ⟨g,r,k⟩:=head_add (I:=I) h hr.1 (hr.2.1 rfl) ha' (hb rfl) ha hr.2.2.1
    refine ⟨g,⟨(k _ (by decide) (by decide)).trans hr.1,fun h => (k _ (by decide) (by decide)).trans (hr.2.1 h),
      (k _ (by decide) (by decide)).trans hr.2.2.1,(k 6062 (by decide) (by decide)).trans hr.2.2.2⟩,?_,
      fun i hi => k _ hi.1 (by unfold away at hi;lia)⟩
    rw [← hr.2.2.2];simpa only [valReg,ite_true] using r
theorem lane_step (h:Ready s.M) (hr:laneReg f s.M a b j z)
    (ha:65536≤a+j/2) (ha':a+j/2 < 2^34)
    (hb:f=true→b+j/2 < 2^34) :
    let N:=(semXIR I (opLane f).ir s).M
    Ready N∧laneReg f N a b (j+1) z ∧
    rd N (a+j/2)=adjust f j z (rd s.M (a+j/2)) (rd s.M (b+j/2)) ∧
      ∀ i,away i→i≠a+j/2→ rd N i=rd s.M i:=by
  obtain ⟨g1,r1,h1,k1⟩:=lane_head (I:=I) h hr ha ha' hb
  obtain ⟨g2,h2,k2⟩:=write g1 (by decide) (show 256≤writeReg f by cases f <;> decide)
    r1.1 ha ha'
  obtain ⟨g3,h3,h4,h5,k3⟩:=trail_spec g2 f ((k2 _ (by decide) (Bounds.apart ha)).trans r1.1)
    (fun e => (k2 _ (by decide) (Bounds.apart ha)).trans (r1.2.1 e))
    ((k2 _ (by decide) (Bounds.apart ha)).trans r1.2.2.1)
  rw [op_lane]
  have hv:256≤valReg f∧valReg f < 65536:=by cases f <;> decide
  refine ⟨g3,⟨h3,h4,h5,(k3 _ (.inr rfl)).trans ((k2 _ hv.1 (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv.2 ha))).trans r1.2.2.2)⟩,
    (k3 _ (.inl (by unfold away;lia))).trans (h2.trans h1),
    fun i hi ne => (k3 _ (.inl hi)).trans ((k2 _ hi.1 ne).trans (k1 _ hi))⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {f:Bool} {z:Word}
def result (f:Bool) (M:Mem) (a b:Nat) (z:Word) (i:Nat) :=
    if f then eval32 (lane M a i) + eval32 z * eval32 (lane M b i)
    else eval32 z * eval32 (lane M a i)
def outside (a j m i:Nat):=i < a+j/2∨a+(j+m+1)/2≤ i
structure Track (f:Bool) (M:Mem) (a b j:Nat) (z:Word) (m:Nat) (N:Mem):Prop where
  reg:laneReg f N a b (j+m) z
  frame : ∀ i,away i→ outside a j m i→ rd N i=rd M i
  changed : ∀ i,j≤ i→i < j+m→eval32 (lane N a i)=result f M a b z i
  same : ∀ i,(i < j∨j+m≤ i)→lane N a i=lane M a i
theorem Track.move (h:Track f M a b j z m N) (ha:65536≤a) (he:Pres N R) :
    Track f M a b j z m R:=by
  have hv:256≤valReg f:=by cases f <;> decide
  have g (i):lane R a i=lane N a i:=by unfold lane;rw [he _ (Nat.le_trans (by decide) (Bounds.step ha))]
  exact ⟨⟨(he _ (by decide)).trans h.reg.1,fun e => (he _ (by decide)).trans (h.reg.2.1 e),
      (he _ (by decide)).trans h.reg.2.2.1,(he _ hv).trans h.reg.2.2.2⟩,
    fun i hi hk => (he _ hi.1).trans (h.frame i hi hk),fun i hi hk => by rw [g,h.changed _ hi hk],
    fun i hi => (g i).trans (h.same _ hi)⟩
def room (a j n:Nat):=65536≤a∧a+(j+n+1)/2≤2^34
def apart (a b j n:Nat):=a+(j+n+1)/2≤b+j/2∨b+(j+n+1)/2≤a+j/2
theorem lane_rd (M:Mem) (a i:Nat):lane M a i=read i (rd M (a+i/2)):=rfl
theorem track_step (ha:room a j n) (hb:f=true→ room b j n∧apart a b j n)
    (hz:z.toNat < 2^32) (hm:m < n) (h:Ready s.M) (hv:Track f M a b j z m s.M) :
    Ready (semXIR I (opLane f).ir s).M∧Track f M a b j z (m+1) (semXIR I (opLane f).ir s).M:=by
  unfold room at ha
  obtain ⟨g,h1,h2,k1⟩:=lane_step (I:=I) h hv.reg (Bounds.step ha.1) (by lia)
    (fun e => by have:=(hb e).1.2;lia)
  let N:=(semXIR I (opLane f).ir s).M
  have other (i:Nat) (hi:i≠j+m):lane N a i=lane s.M a i:=by
    rw [lane_rd,lane_rd]
    by_cases he:i/2=(j+m)/2
    · rw [he]
      change read _ (rd (semXIR I (opLane f).ir s).M _)=_
      rw [h2,adjust_other _ _ _ _ _ _ hz (by lia)]
    · exact congrArg (read i) (k1 _ (by unfold away;lia) (by lia))
  have her:eval32 (lane N a (j+m))=result f M a b z (j+m):=by
    rw [lane_rd]
    change eval32 (read _ (rd (semXIR I (opLane f).ir s).M _))=_
    rw [h2,adjust_same _ _ _ _ _ hz,←lane_rd,←lane_rd,hv.same (j+m) (.inr le_rfl),result]
    split
    · rename_i e
      obtain ⟨hl,hh⟩:=hb e
      unfold room at hl
      unfold apart at hh
      rw [lane_rd _ b,lane_rd M b,hv.frame _ (by unfold away;lia) (by unfold outside;lia)]
    · rfl
  rw [Nat.add_assoc] at h1
  refine ⟨g,⟨h1,?_,?_,?_⟩⟩
  · intro i hi hl
    unfold outside at hl
    exact (k1 i hi (by lia)).trans (hv.frame _ hi (by unfold outside;lia))
  · intro i hi hi'
    by_cases he:i=j+m
    · subst i; exact her
    · exact (congrArg eval32 (other _ he)).trans (hv.changed i hi (by lia))
  · intro i hi
    exact (other _ (by lia)).trans (hv.same i (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {f:Bool} {z:Word}
theorem row_run (I:Array Word) (h:Ready s.M) (hc:200≤c) (hc':c < 230)
    (hn:n≤k) (hk:k < 2^64) (he:rd s.M 6073=toWord n)
    (ha:room a j n) (hb:f=true→ room b j n∧apart a b j n)
    (hr:laneReg f s.M a b j z) (hz:z.toNat < 2^32) :
    let t:=semXIR I (Op.repeatK c 6073 k (opLane f)).ir s
    Ready t.M∧Track f s.M a b j z n t.M:=by
  exact run_loop I _ (Track f s.M a b j z) h hc hc' (by decide) hn hk he
    ⟨hr,fun _ _ _ => rfl,fun i hi hi' => (by lia),fun _ _ => rfl⟩
    (fun _ _ _ ht e => ht.move ha.1 e) (fun _ _ hm h' hv => track_step ha hb hz hm h' hv)
theorem scale (I:Array Word) (h:Ready s.M) (hc:200≤c) (hc':c < 230)
    (hn:n≤k) (hk:k < 2^64) (he:rd s.M 6073=toWord n)
    (ha:room a j n) (hp:rd s.M 6061=toWord (a+j/2))
    (hj:rd s.M 6063=shift j) (hz:(rd s.M 6072).toNat < 2^32) :
    let t:=semXIR I (Op.repeatK c 6073 k Dual.z7).ir s
    Ready t.M∧Track false s.M a a j (rd s.M 6072) n t.M :=
  row_run I h hc hc' hn hk he ha (f:=false) (b:=a) (fun e => False.elim (Bool.false_ne_true e))
    ⟨hp,fun e => False.elim (Bool.false_ne_true e),hj,rfl⟩ hz
theorem axpy (I:Array Word) (h:Ready s.M) (hc:200≤c) (hc':c < 230)
    (hn:n≤k) (hk:k < 2^64) (he:rd s.M 6073=toWord n)
    (ha:room a j n) (hb:room b j n) (hd:apart a b j n)
    (hp:rd s.M 6061=toWord (a+j/2)) (hq:rd s.M 6060=toWord (b+j/2))
    (hj:rd s.M 6063=shift j) (hz:(rd s.M 6062).toNat < 2^32) :
    let t:=semXIR I (Op.repeatK c 6073 k Dual.z8).ir s
    Ready t.M∧Track true s.M a b j (rd s.M 6062) n t.M :=
  row_run I h hc hc' hn hk he ha (f:=true) (b:=b) (fun _ => ⟨hb,hd⟩)
    ⟨hp,fun _ => hq,hj,rfl⟩ hz
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyLanes
section SourceV15RestoreTinyEliminate
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
def origin:=7519461376
def finish:=origin+16096*48
def idbase:=9940500480
def idend:=idbase+16096
def ptr (i:Nat):=origin + i*48
abbrev Idx:=Fin 16096
abbrev Block:=Table H 16096
abbrev Order:=Labels 16096
def Active (M:Mem) (i:Nat) (v:Nat→H) :=
  ∀ k,k < 96→eval32 (lane M (ptr i) k)=embed (v k)
def Stored (M:Mem) (B:Block) := ∀ i,Active M i.val (B i)
def Labelled (M:Mem) (σ:Order) := ∀ i,rd M (idbase + i.val)=toWord (68096+(σ i).val)
variable {B:Block} {σ:Order} {p:Idx} {v w:Nat→H}
attribute [local irreducible] semXIR entryK
theorem ptr_lo (i:Nat):65536≤ptr i:=by unfold ptr origin;exact Bounds.step (by decide)
theorem ptr_hi (i:Idx):ptr i.val + 48≤2^34:=by unfold ptr origin;lia
theorem ptr_bound (i:Idx) (hk:k < 96) :
    origin≤ptr i.val + k/2∧ptr i.val + k/2 < finish:=by unfold finish ptr;omega
theorem ptr_ne {i j:Idx} (he:i≠j):ptr i.val≠ptr j.val:=by have hv:i.val≠j.val:=fun e => he (Fin.ext e); unfold ptr;lia
theorem ptr_room (i:Idx):room (ptr i.val) 0 96:=⟨ptr_lo i.val,ptr_hi i⟩
theorem ptr_apart {i j:Idx} (he:i≠j):apart (ptr i.val) (ptr j.val) 0 96:=by
  have hv:i.val≠j.val:=fun e => he (Fin.ext e)
  unfold apart ptr;lia
theorem Active.move (h:Active M i v) (he : ∀ l,ptr i≤l→l < ptr i+48→ rd N l=rd M l) :
    Active N i v:=by
  intro k hk
  exact (congrArg (fun x => eval32 (read k x)) (he _ (Nat.le_add_right _ _) (by lia))).trans (h _ hk)
theorem Stored.move (h:Stored M B) (he : ∀ l,origin≤l→l < finish→ rd N l=rd M l) :
    Stored N B:=by
  intro i
  exact (h i).move fun l hi hj => he l (by unfold ptr at hi;lia)
    (by unfold ptr at hj; unfold finish;lia)
theorem Labelled.move (h:Labelled M σ)
    (he : ∀ l,idbase≤l→l < idend→ rd N l=rd M l) :
    Labelled N σ :=
  fun i => (he _ (Nat.le_add_right _ _) (by unfold idend;lia)).trans (h i)
theorem Track.preserve {f:Bool} {z:Word} (ht:Track f M (ptr p.val) b 0 z 96 N)
    {i:Idx} (hi:i≠p) (hv:Active M i.val v):Active N i.val v :=
  hv.move fun l hl hu => ht.frame l (by have:=ptr_lo i.val;unfold away;lia)
    (by have hf:i.val≠p.val:=fun e => hi (Fin.ext e);unfold outside;unfold ptr at hl hu ⊢;lia)
theorem held_axpy {z:Word} (ht:Track true M (ptr p.val) (ptr i) 0 z 96 N)
    (hv:Active M p.val v) (hw:Active M i w) {x:H} (hx:eval32 z=embed x) :
    Active N p.val (fun k => v k + x*w k):=by
  intro k hk
  rw [ht.changed k (Nat.zero_le _) (hk),result,ite_eq_left rfl,hv k hk,hw k hk,hx,map_add,map_mul]
theorem held_scale {z:Word} (ht:Track false M (ptr p.val) b 0 z 96 N)
    (hv:Active M p.val v) {x:H} (hx:eval32 z=embed x) :
    Active N p.val (fun k => x*v k):=by
  intro k hk
  rw [ht.changed k (Nat.zero_le _) (hk),result,ite_eq_right (by decide),hv k hk,hx,map_mul]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {p q:Idx} {v w:Nat→H}
def beginAx:Op := .seq (.seq (.block [.op .add 6047 6057 6045]) (.load 6062 6047))
   (.block [.op .shr 6062 6062 6043,.op .and 6062 6062 3017,.op .xor 6060 6315 3015,
     .op .xor 6061 6057 3015,.const 6063 0,.const 6073 96])
theorem z9_eq (s:St) (I:Array Word) :
    semXIR I Dual.z9.ir s=semXIR I (Op.repeatK 204 6073 96 Dual.z8).ir
      (semXIR I beginAx.ir s):=by
  simp only [Dual.z9,beginAx,Op.ir,semXIR_seq]
theorem beginAx_spec (h:Ready s.M) (hp:rd s.M 6057=toWord (ptr p.val))
    (hq:rd s.M 6315=toWord (ptr q.val))
    (hj:rd s.M 6045=toWord (j/2)) (hr:rd s.M 6043=shift j) (hl:j < 96) :
    let M:=(semXIR I beginAx.ir s).M
    Ready M∧rd M 6073=toWord 96∧rd M 6061=toWord (ptr p.val) ∧
      rd M 6060=toWord (ptr q.val)∧rd M 6063=shift 0∧rd M 6062=lane s.M (ptr p.val) j ∧
      ∀ i,256≤ i→i≠6047→(i < 6060∨6073 < i)→ rd M i=rd s.M i:=by
  have hs:=h.size
  have hlo:=ptr_lo p.val
  have hhi:=ptr_hi p
  have ep:XOp.add.eval (rd s.M 6057) (rd s.M 6045)=toWord (ptr p.val+j/2):=by
    rw [hp,hj];exact toWord_add _ _
  simp only [beginAx,Op.ir,semXIR]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · apply Ready.block
    · apply Ready.set
      · apply h.block;simp +decide [Prim.dst,frozen]
      · decide
      · unfold frozen;decide
    · simp +decide [Prim.dst,frozen]
  · simp (disch:=first | decide | (simp only [size_set,size_runPrims];refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
    rfl
  · simp (disch:=first | decide | (simp only [size_set,size_runPrims];refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval,hp]
    exact BitVec.xor_zero
  · simp (disch:=first | decide | (simp only [size_set,size_runPrims];refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval,hq]
    exact BitVec.xor_zero
  · simp (disch:=first | decide | (simp only [size_set,size_runPrims];refine Bounds.below hs ?_;decide)) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
    rfl
  · simp (disch:=first | decide | ((try simp only [size_set,size_runPrims]);exact Bounds.below hs (by decide)) | omega) only
      [runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ep,hr,h.mask,read_shr,
       toNat_toWord (by lia:ptr p.val+j/2 < 2^64)]
    rfl
  · intro i hi hne h'
    simp (disch:=first | decide | exact hne.symm | (apply lane_outside h' <;> decide) | omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem z9_spec (h:Ready s.M) (hp:rd s.M 6057=toWord (ptr p.val))
    (hq:rd s.M 6315=toWord (ptr q.val)) (hne:p≠q)
    (hj:rd s.M 6045=toWord (j/2)) (hr:rd s.M 6043=shift j) (hl:j < 96)
    (hv:Active s.M p.val v) (hw:Active s.M q.val w) :
    let M:=(semXIR I Dual.z9.ir s).M
    Ready M∧Active M p.val (fun k => v k + v j * w k) ∧
      ∀ i,256≤ i→i≠6047→(i < 6060∨6073 < i)→(i < ptr p.val∨ptr p.val+48≤ i) →
        rd M i=rd s.M i:=by
  obtain ⟨g,rn,ra,rb,rs,rv,hk⟩:=beginAx_spec (I:=I) h hp hq hj hr hl
  have he:(lane s.M (ptr p.val) j).toNat < 2^32:=half_lt _ _
  obtain ⟨gt,ht⟩:=axpy I g (c:=204) (by decide) (by decide) (k:=96) (by decide)
    (by decide) rn (ptr_room p) (ptr_room q) (ptr_apart hne) ra rb rs (by rw [rv];exact he)
  rw [z9_eq]
  refine ⟨gt,held_axpy ht (hv.move ?_) (hw.move ?_) (by rw [rv];exact hv _ hl),?_⟩
  · intro i hi h'
    have:=ptr_lo p.val
    exact hk i (by lia) (by lia) (by lia)
  · intro i hi h'
    have:=ptr_lo q.val
    exact hk i (by lia) (by lia) (by lia)
  · intro i hi hne hne' hg
    exact (ht.frame _ (by unfold away;lia) (by unfold outside;lia)).trans (hk i hi hne hne')
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {p q:Idx} {v w:Nat→H}
def elide (q:Idx) (j:Nat) (B:Block):Block:=fun i k =>
  if i=q then B q k else B i k + B i j * B q k
def spare (i:Nat):=256≤ i∧i≠6018∧i≠6047∧i≠6048∧i≠6057∧(i < 6060∨6073 < i)
def compare:Op := .block [.op .eq 6018 6057 6315]
def advance:Op := .block [.op .add 6057 6057 6116,.op .sub 6048 6048 3006]
def decideOp:Op := .branch 6018 Dual.z2 Dual.z9
theorem z10_eq (s:St) (I:Array Word) :
    semXIR I Dual.z10.ir s=semXIR I advance.ir
      (semXIR I decideOp.ir (semXIR I compare.ir s)):=by
  simp only [Dual.z10,compare,advance,decideOp,Op.ir,semXIR_seq]
theorem compare_eq (h:Ready s.M) (hp:rd s.M 6057=toWord (ptr p.val))
    (hq:rd s.M 6315=toWord (ptr q.val)) :
    let N:=(semXIR I compare.ir s).M
    Ready N∧(rd N 6018=0↔p≠q) ∧ ∀ i,i≠6018→ rd N i=rd s.M i:=by
  have hs:=h.size
  have hi:toWord (ptr p.val)=toWord (ptr q.val)↔p=q:=by
    constructor
    · intro he
      have e:=congrArg BitVec.toNat he
      rw [toNat_toWord (by have:=ptr_hi p;lia),toNat_toWord (by have:=ptr_hi q;lia)] at e
      exact Classical.byContradiction fun h => ptr_ne h e
    · rintro rfl;rfl
  simp only [compare,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run]
  refine ⟨h.set (by decide) (by unfold frozen;decide),?_,fun _ ne => rd_set_ne ne.symm⟩
  rw [rd_set_self (by exact Bounds.below hs:6018 < s.M.size),hp,hq]
  simp [XOp.eval,hi]
theorem advance_eq (h:Ready s.M) (hp:rd s.M 6057=toWord (ptr i))
    (hw:rd s.M 6116=toWord 48) :
    let N:=(semXIR I advance.ir s).M
    Ready N∧rd N 6057=toWord (ptr (i+1)) ∧
      ∀ i,i≠6057→i≠6048→ rd N i=rd s.M i:=by
  have hs:=h.size
  simp only [advance,Op.ir,semXIR]
  refine ⟨h.block (by simp +decide [Prim.dst,frozen]),?_,?_⟩
  · simp (disch:=first | decide | (refine Nat.lt_of_lt_of_le ?_ hs;decide)) only [runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne,rd_set_self,hp,hw,XOp.eval,toWord_add,ptr,add_mul,one_mul,Nat.add_assoc]
  · intro i hi hk;simp (disch:=first | decide | omega) only [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
theorem empty_eq (h:Ready s.M):(semXIR I Dual.z2.ir s).M=s.M:=by
  simp only [Dual.z2,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,h.zero,XOp.eval]
  rw [show rd s.M 6017 ^^^ 0=rd s.M 6017 from BitVec.xor_zero,set_rd_self]
theorem decide_spec (h:Ready s.M) (hp:rd s.M 6057=toWord (ptr p.val))
    (hq:rd s.M 6315=toWord (ptr q.val)) (he:rd s.M 6018=0↔p≠q)
    (hj:rd s.M 6045=toWord (j/2)) (hr:rd s.M 6043=shift j) (hl:j < 96)
    (hv:Active s.M p.val (B p)) (hw:Active s.M q.val (B q)) :
    let N:=(semXIR I decideOp.ir s).M
    Ready N∧Active N p.val (elide q j B p) ∧
      ∀ i,256≤ i→i≠6047→(i < 6060∨6073 < i)→(i < ptr p.val∨ptr p.val+48≤ i) →
        rd N i=rd s.M i:=by
  rw [decideOp,Op.ir,semXIR]
  split
  · rename_i hx
    simp only [Active] at *;simp only [elide,ite_eq_right (he.mp hx)]
    exact z9_spec (I:=I) h hp hq (he.mp hx) hj hr hl hv hw
  · rename_i hx
    have heq:=Classical.byContradiction (fun hn => hx (he.mpr hn))
    subst p
    rw [empty_eq h]
    exact ⟨h,by simpa only [Active,elide,ite_true] using hw,fun _ _ _ _ _ => rfl⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {p q:Idx}
def keep (i:Nat):=spare i∧(i < origin∨finish≤ i)
structure Pass (M:Mem) (B:Block) (q:Idx) (j n:Nat) (N:Mem):Prop where
  dst:rd N 6057=toWord (ptr n)
  src:rd N 6315=toWord (ptr q.val)
  index:rd N 6045=toWord (j/2)
  rot:rd N 6043=shift j
  pitch:rd N 6116=toWord 48
  before : ∀ i:Idx,i.val < n→Active N i.val (elide q j B i)
  after : ∀ i:Idx,n≤ i.val→Active N i.val (B i)
  frame : ∀ i,keep i→ rd N i=rd M i
theorem Pass.pivot (h:Pass M B q j n N):Active N q.val (B q):=by
  by_cases hn:n≤q.val
  · exact h.after q hn
  · simpa only [Active,elide,ite_true] using h.before q (by lia)
theorem Pass.move (h:Pass M B q j n N) (he:Pres N R):Pass M B q j n R :=
  ⟨(he _ (by decide)).trans h.dst,(he _ (by decide)).trans h.src,
   (he _ (by decide)).trans h.index,(he _ (by decide)).trans h.rot,(he _ (by decide)).trans h.pitch,
   fun i hi => (h.before i hi).move fun l hl _ => he _ (by have:=ptr_lo i.val;lia),
   fun i hi => (h.after i hi).move fun l hl _ => he _ (by have:=ptr_lo i.val;lia),
   fun i hi => (he _ hi.1.1).trans (h.frame i hi)⟩
theorem pass_step (hl:j < 96) (hn:n < 16096) (h:Ready s.M) (hv:Pass M B q j n s.M) :
    Ready (semXIR I Dual.z10.ir s).M∧Pass M B q j (n+1) (semXIR I Dual.z10.ir s).M:=by
  let p:Idx:=⟨n,hn⟩
  have hlo:=ptr_lo n
  obtain ⟨g1,h1,k1⟩:=compare_eq (I:=I) h (p:=p) hv.dst hv.src
  obtain ⟨g2,h2,k2⟩:=decide_spec (I:=I) g1 (p:=p) (q:=q) (B:=B)
    ((k1 _ (by decide)).trans hv.dst) ((k1 _ (by decide)).trans hv.src)
    h1 ((k1 _ (by decide)).trans hv.index) ((k1 _ (by decide)).trans hv.rot) hl
    ((hv.after p le_rfl).move fun i hi _ => k1 _ (by have:=ptr_lo p.val;lia))
    (hv.pivot.move fun i hi _ => k1 _ (by have:=ptr_lo q.val;lia))
  have k12 (i) (hi:256≤ i) (he:i≠6018) (hne:i≠6047)
      (hs:i < 6060∨6073 < i) (hd:i < ptr n∨ptr n+48≤ i) :=
    (k2 i hi hne hs hd).trans (k1 i he)
  obtain ⟨g3,h3,k3⟩:=advance_eq (I:=I) g2
    ((k12 6057 (by decide) (by decide) (by decide) (by decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans hv.dst)
    ((k12 6116 (by decide) (by decide) (by decide) (by decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans hv.pitch)
  have k' (i) (hi:spare i) (hd:i < ptr n∨ptr n+48≤ i) :=
    (k3 _ hi.2.2.2.2.1 hi.2.2.2.1).trans
      (k12 i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.2.2 hd)
  rw [z10_eq]
  refine ⟨g3,h3,(k' _ (by unfold spare;decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans hv.src,
    (k' _ (by unfold spare;decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans hv.index,
    (k' _ (by unfold spare;decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans hv.rot,
    (k' _ (by unfold spare;decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans hv.pitch,?_,?_,?_⟩
  · intro i hi
    have:=ptr_lo i.val
    by_cases e:i=p
    · subst i; exact h2.move fun l hl _ => k3 _ (by lia) (by lia)
    · have he:i.val≠n:=fun x => e (Fin.ext x)
      exact (hv.before i (by unfold p at e;lia)).move fun l hl hu =>
        k' _ (by unfold spare;lia) (by unfold p at e;unfold ptr at hl hu ⊢;lia)
  · intro i hi
    have:=ptr_lo i.val
    exact (hv.after i (by lia)).move fun l hl hu => k' _
      (by unfold spare;lia) (by unfold ptr at hl hu ⊢;lia)
  · intro i hi
    exact (k' _ hi.1 (by have:=hi.2; unfold finish at this;unfold ptr;lia)).trans (hv.frame _ hi)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Work
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
variable {s u:St} {M N R:Mem} {I:Array Word} {i j a b k n c d m:Nat}
variable {B:Block} {p q:Idx}
def eraseOp:Op := .block [.op .xor 6048 6309 3015,.op .xor 6057 6311 3015]
def eraseAll:Op := .seq eraseOp (.repeatK 203 6048 16096 Dual.z10)
theorem copyRead {x y:Nat} {w:Word} (hx:rd M x=w) (hy:rd M y=0) :
    XOp.xor.eval (rd M x) (rd M y)=w:=
  (congrArg₂ XOp.xor.eval hx hy).trans BitVec.xor_zero
theorem erase_spec (I:Array Word) (h:Ready s.M) (hj:j < 96)
    (hq:rd s.M 6315=toWord (ptr q.val)) (hi:rd s.M 6045=toWord (j/2))
    (hr:rd s.M 6043=shift j) (hw:rd s.M 6116=toWord 48)
    (he:rd s.M 6309=toWord 16096) (ho:rd s.M 6311=toWord origin)
    (hb:Stored s.M B) :
    let N:=(semXIR I eraseAll.ir s).M
    Ready N∧Stored N (elide q j B) ∧ ∀ i,keep i→ rd N i=rd s.M i:=by
  let t:=semXIR I eraseOp.ir s
  have hs:=h.size
  have hg:Ready t.M:=by
    simp only [t,eraseOp,Op.ir,semXIR]
    exact h.block (by simp +decide [Prim.dst,frozen])
  have hd:rd t.M 6057=toWord (ptr 0):=by
    rw [ptr,Nat.zero_mul,Nat.add_zero]
    refine Eq.trans ?_ (copyRead ho h.zero)
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [t,eraseOp,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  have hn:rd t.M 6048=toWord 16096:=by
    refine Eq.trans ?_ (copyRead he h.zero)
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [t,eraseOp,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne]
  have hk (i) (hi:i≠6048) (hj:i≠6057):rd t.M i=rd s.M i:=by
    simp (disch:=first | decide | omega) only [t,eraseOp,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  have h0:Pass s.M B q j 0 t.M :=
    ⟨hd,(hk _ (by decide) (by decide)).trans hq,(hk _ (by decide) (by decide)).trans hi,
     (hk _ (by decide) (by decide)).trans hr,(hk _ (by decide) (by decide)).trans hw,
     fun _ h' => (by lia),fun i _ => (hb i).move fun l hl _ => by
       have:=ptr_lo i.val;exact hk _ (by lia) (by lia),
     fun i hi => hk _ hi.1.2.2.2.1 hi.1.2.2.2.2.1⟩
  obtain ⟨g,z⟩:=run_loop I Dual.z10 (Pass s.M B q j) hg (c:=203) (k:=16096) (by decide)
    (by decide) (by decide) le_rfl (by decide) hn h0 (fun _ _ _ v e => v.move e)
    (fun _ _ hm h v => pass_step hj hm h v)
  rw [eraseAll,Op.ir,semXIR_seq]
  exact ⟨g,fun i => z.before i i.isLt,z.frame⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Tiny
end SourceV15RestoreTinyEliminate
section SourceHybridDecoderSupport
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Support
open Quad Quad.Outer Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
variable {F I:Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] {d:Nat}
variable {D:I→Col F d} {S:Finset I} {e:I→F} {s:Col F d}
variable {p:Fin d} {i j:I}
def inside (S:Finset I) (e:I→F) := ∀ i∉S,e i=0
omit [Fintype I] [DecidableEq F] in
theorem nonzero_in (he:inside S e) (hi:e i≠0):i∈S :=
  by_contra fun h => hi (he i h)
omit [DecidableEq F] in
theorem zero (hd:separates D) (hs:S.card≤2)
    (he:inside S e) (hz:syn D e=0):e=0 :=
  hd e ⟨S,Nat.le_trans hs (by decide),he⟩ hz
omit [DecidableEq F] in
theorem single (hd:separates D) (hs:S.card≤2)
    (he:inside S e) (heq:syn D e=s) (hp:s p≠0)
    (hi:residual s p (D i)=0) :
    e=oneCorrection D s p i∧i∈S:=by
  have hh:e=oneCorrection D s p i :=
    unique hd ⟨S,hs,he⟩ (two_few _ _ _ _) (heq.trans (one_ok hd s p i hp hi).symm)
  refine ⟨hh,nonzero_in he ?_⟩
  intro hz
  have hi':e=0:=by
    rw [hh] at hz ⊢
    simp [oneCorrection,two] at hz
    funext j
    simp [oneCorrection,two,hz]
  exact hp (by rw [← heq,hi'];simp [syn])
omit [Fintype I] [DecidableEq F] in
theorem at_most_two (hs:S.card≤2) (hi:i∈S) (hj:j∈S) (hne:i≠j) :
    S={i,j}:=by
  apply Eq.symm
  exact eq_of_subset_of_card_le (by rw [insert_subset_iff,singleton_subset_iff];exact ⟨hi,hj⟩) (by simpa [hne] using hs)
theorem pair (hd:separates D) (hs:S.card≤2)
    (he:inside S e) (heq:syn D e=s) (hp:s p≠0)
    (hn : ∀ a,residual s p (D a)≠0) (hne:i≠j)
    (hm:normCol (residual s p (D i))=normCol (residual s p (D j))) :
    S={i,j}:=by
  have hr:e=twoCorrection D s p i j :=
    unique hd ⟨S,hs,he⟩ (two_few _ _ _ _) (heq.trans (two_ok hd s p i j hne (hn i) hm).symm)
  obtain ⟨a,b,hab,hx,he'⟩ : ∃ a b:F,a≠0∧b≠0∧e=two i j a b:=by
    unfold twoCorrection at hr
    dsimp only at hr
    generalize h1:(unit (residual s p (D i)))⁻¹ / divisor D s p i j=a at hr
    generalize h2 : -(unit (residual s p (D j)))⁻¹ / divisor D s p i j=b at hr
    have rel:=relation D s p hp i j a b (fun k =>
      ((syn_two D i j a b k).symm.trans (by rw [← hr,heq])))
    have both:a=0→b=0→False:=by
      intro ha hb
      exact hp (by rw [← heq,hr,syn_two,ha,hb];ring)
    have ha:a≠0:=by
      intro ha
      have hb:b≠0:=both ha
      exact hn j (by funext k; simpa [ha,hb] using rel k)
    have hb:b≠0:=by
      intro hb
      exact hn i (by funext k; simpa [ha,hb] using rel k)
    exact ⟨a,b,ha,hb,hr⟩
  apply at_most_two hs _ _ hne
  · exact nonzero_in he (by simp [he',two,hne,hab])
  · exact nonzero_in he (by simp [he',two,Ne.symm hne,hx])
theorem unique_other (hd:separates D) (hp:s p≠0)
    (hi:residual s p (D i)=0) {a b:I}
    (ha:residual s p (D a)≠0) (hb:residual s p (D b)≠0)
    (hk:normCol (residual s p (D a))=normCol (residual s p (D b))):a=b:=by
  by_contra hne
  have eq:oneCorrection D s p i=twoCorrection D s p a b :=
    unique hd (two_few _ _ _ _) (two_few _ _ _ _) ((one_ok hd s p i hp hi).trans
      (two_ok hd s p a b hne ha hk).symm)
  have hia:i≠a:=by intro e; subst a; contradiction
  have hib:i≠b:=by intro e; subst b; contradiction
  have hz:oneCorrection D s p i i=0:=by rw [eq];simp [twoCorrection,two,hia,hib]
  have h:=one_ok hd s p i hp hi
  simp only [oneCorrection,two,ite_true,add_zero] at hz
  exact hp (by rw [← h,oneCorrection,syn_two,hz];ring)
omit [DecidableEq F] [Fintype I] [DecidableEq I] in
theorem two_by_two (a b s:Col F d) (p q:Fin d) (x y:F)
    (ha:a p≠0) (hd:b q - (b p/a p)*a q≠0)
    (hs : ∀ u,s u=x*a u+y*b u) :
    let t:=s p / a p
    let v:=(s q - t*a q)/(b q - (b p/a p)*a q)
    t - v*(b p/a p)=x∧v=y:=by
  dsimp only
  have hv:(s q - (s p / a p)*a q)/(b q - (b p/a p)*a q)=y:=by
    rw [div_eq_iff hd,hs,hs];field_simp;ring
  rw [hv,hs]
  exact ⟨by field_simp;ring,rfl⟩
end Lvm6.Hybrid.Decoder.Walk.Dense.Support
end SourceHybridDecoderSupport
section SourceHybridDecoderLocate
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Support
open Quad Quad.Outer Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F I:Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] {d:Nat}
variable {D:I→Col F d} {S:Finset I} {e:I→F} {s:Col F d}
variable {p:Fin d} {i j:I}
theorem inside_pair (he:inside {i,j} e) (hne:i≠j) :
    e=two i j (e i) (e j):=by
  funext t
  by_cases hi:t=i
  · subst t; simp [two,hne]
  by_cases hj:t=j
  · subst t; simp [two,Ne.symm hne]
  simp [two,hi,hj,he t (by simp [hi,hj])]
theorem split (he:inside {i,j} e) (hne:i≠j) (k:Fin d) :
    syn D e k=e i * D i k + e j * D j k :=
  (congrArg (fun f => syn D f k) (inside_pair he hne)).trans (syn_two D i j (e i) (e j) k)
theorem independent (hd:separates D) (hne:i≠j) {a b:F}
    (h : ∀ k,a * D i k + b * D j k=0):a=0∧b=0:=by
  have hz:syn D (two i j a b)=0:=by
    funext k; rw [syn_two,h];rfl
  obtain ⟨R,hr,he⟩:=two_few i j a b
  have hq:=hd _ ⟨R,Nat.le_trans hr (by decide),he⟩ hz
  exact ⟨by simpa [two,hne] using congrFun hq i,by simpa [two,Ne.symm hne] using congrFun hq j⟩
theorem denom (hd:separates D) (hne:i≠j) (_hp:D i p≠0) :
    ∃ q,D j q - (D j p/D i p) * D i q≠0:=by
  by_contra! h
  have hr:=independent hd hne (a := -(D j p/D i p)) (b:=1)
    (fun k => by rw [neg_mul,one_mul,add_comm,← sub_eq_add_neg];exact h k)
  exact one_ne_zero hr.2
theorem single_first (hd:separates D) (hp:s p≠0) (hi:residual s p (D i)=0) :
    D i p≠0:=by
  have h:=congrFun (one_ok hd s p i hp hi) p
  intro hz
  rw [oneCorrection,syn_two,hz,mul_zero,zero_mul,add_zero] at h
  exact hp h.symm
theorem pair_first (he:inside {i,j} e) (hne:i≠j) (hp:syn D e p≠0)
    (hi:D i p=0):D j p≠0:=by
  intro hj
  exact hp (by rw [split he hne,hi,hj,mul_zero,mul_zero,add_zero])
theorem equal_residual (hi:residual s p (D i)=0) (hne:i≠j)
    (he:inside {i,j} e) (k:Fin d) :
    residual s p (syn D e) k=e j * residual s p (D j) k:=by
  have hz:D i k=D i p / s p * s k:=sub_eq_zero.mp (congrFun hi k)
  unfold Quad.Outer.residual
  rw [split he hne,split he hne,hz]
  simp only [div_eq_mul_inv];ring
theorem second_exists (hs:S.card≤2) (ht:i∈S) (hi:residual s p (D i)=0)
    (he:inside S e) (hy:residual s p (syn D e)≠0) :
    ∃ j,i≠j∧S={i,j}∧residual s p (D j)≠0 ∧
      normCol (residual s p (syn D e))=normCol (residual s p (D j)):=by
  have ht' : ∃ j∈S,i≠j:=by
    by_contra! hn
    have hx:e=two i i (e i) 0:=by
      funext a
      by_cases ha:a=i
      · subst a; simp [two]
      simp [two,ha,he a (fun h => ha (hn a h).symm)]
    apply hy
    rw [hx]
    funext k
    change residual s p _ k=0
    have hz:D i k=D i p / s p * s k:=sub_eq_zero.mp (congrFun hi k)
    unfold Quad.Outer.residual
    rw [syn_two,syn_two,hz]
    simp only [div_eq_mul_inv];ring
  obtain ⟨j,hj,hne⟩:=ht'
  have eq:=at_most_two hs ht hj hne
  rw [eq] at he
  have hx:=equal_residual hi hne he
  have hz:e j≠0:=by
    intro h
    apply hy;funext k;rw [hx,h,zero_mul];rfl
  have hr:residual s p (D j)≠0:=by
    intro h
    apply hy;funext k;rw [hx,h];simp
  exact ⟨j,hne,eq,hr,norm_scale hz hx⟩
theorem second (hd:separates D) (hs:S.card≤2) (hp:s p≠0) (ht:i∈S)
    (hi:residual s p (D i)=0) (he:inside S e) (hy:residual s p (syn D e)≠0)
    (hk:normCol (residual s p (syn D e))=normCol (residual s p (D j))) :
    i≠j∧S={i,j}:=by
  obtain ⟨a,hne,eq,hn,hr⟩:=second_exists hs ht hi he hy
  have hb:residual s p (D j)≠0:=by
    intro hz
    rw [hz] at hk
    apply hy
    have hu:=unit_ne hy
    funext k
    have:=congrFun hk k
    simpa [normCol,hu] using this
  have heq:=unique_other hd hp hi hn hb (hr.symm.trans hk)
  subst a
  exact ⟨hne,eq⟩
theorem no_second (hd:separates D) (hs:S.card≤2) (hp:s p≠0)
    (hi:residual s p (D i)=0) (he:inside S e) (hy:residual s p (syn D e)=0) :
    e=oneCorrection D (syn D e) p i:=by
  have ha:=single_first hd hp hi
  have h:syn D (oneCorrection D (syn D e) p i)=syn D e:=by
    funext k
    have hz:D i k=D i p / s p * s k:=sub_eq_zero.mp (congrFun hi k)
    have ht:syn D e k=syn D e p / s p * s k:=sub_eq_zero.mp (congrFun hy k)
    rw [oneCorrection,syn_two,zero_mul,add_zero,hz,ht]
    field_simp
  exact unique hd ⟨S,hs,he⟩ (two_few _ _ _ _) h.symm
theorem correct_both (hi:D i p≠0) (hne:i≠j) (he:inside {i,j} e)
    {q:Fin d} (hden:D j q - (D j p/D i p)*D i q≠0) :
    let t:=syn D e p / D i p
    let v:=(syn D e q - t*D i q)/(D j q - (D j p/D i p)*D i q)
    e=two i j (t - v*(D j p/D i p)) v:=by
  have h:=two_by_two (D i) (D j) (syn D e) p q (e i) (e j) hi hden (split he hne)
  dsimp only at h ⊢
  rw [h.1,h.2]
  exact inside_pair he hne
end Lvm6.Hybrid.Decoder.Walk.Dense.Support
end SourceHybridDecoderLocate
section SourceOrdinaryKSRepair
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
abbrev Lanes:=Fin 75
abbrev Slot:=Fin 84186
abbrev Pos:=Fin 84192
abbrev Axis:=Fin 12
abbrev Vec:=Col H 12
def ix (i:Slot):Pos:=⟨atRow i,by unfold atRow;split <;> lia⟩
def spare:Pos:=⟨68095,by decide⟩
theorem ix_inj:Function.Injective ix:=by
  intro i j he
  apply Fin.ext
  have h:=congrArg Fin.val he
  simp only [ix,atRow] at h
  split_ifs at h <;> lia
theorem ix_ne (i:Slot):ix i≠spare:=by
  intro h
  have he:=congrArg Fin.val h
  simp only [ix,atRow,spare] at he
  split at he <;> omega
structure Data where
  D:Slot→Vec
  e:Lanes→Slot→H
  S:Finset Slot
  D':Pos→Vec
  sparse:S.card≤2
  inside : ∀ l,Support.inside S (e l)
  sep:separates D
  actual : ∀ i,D' (ix i)=D i
  dummy : ∀ i,68090≤ i.val→i.val < 68096→D' i=0
variable (r:Data)
def Data.syn (l:Lanes):Vec:=Outer.syn r.D (r.e l)
theorem Data.lifted {i:Pos} (hi:r.D' i≠0) : ∃ j,ix j=i:=by
  by_cases h:i.val < 68090
  · exact ⟨⟨i.val,Nat.lt_trans h (by decide)⟩,Fin.ext (by simp [ix,atRow,h])⟩
  have hu:68096≤ i.val:=by_contra fun hu => hi (r.dummy i (by lia) (by lia))
  exact ⟨⟨i.val-6,by lia⟩,Fin.ext (by simp only [ix,atRow];split <;> omega)⟩
theorem Data.default:r.D' spare=0:=r.dummy spare (by decide) (by decide)
theorem norm_zero (v:Vec):normCol v=0↔v=0:=by
  constructor
  · intro h
    by_contra hn
    apply hn
    funext i
    have he:v i / unit v=0:=congrFun h i
    exact (div_eq_zero_iff.mp he).resolve_right (unit_ne hn)
  rintro rfl
  funext i
  rw [normCol,Pi.zero_apply,zero_div]
def res (s:Vec) (p:Axis) (v:Vec):=residual s p v
theorem res0 (s:Vec) (p:Axis):res s p 0=0:=by
  funext i
  simp [res,Outer.residual]
def score (s:Vec) (p:Axis) (v:Vec):=normCol (res s p v)
structure Active (r:Data) (s:Vec) (p:Axis):Prop where
  nonzero:s p≠0
  arises : ∃ l,r.syn l=s
def lone (s:Vec) (p:Axis) (v:Vec):Prop:=res s p v=0∧v p≠0
def twin (s:Vec) (p:Axis) (i j:Pos):Prop :=
  i < j∧score s p (r.D' i)≠0∧score s p (r.D' i)=score s p (r.D' j)
def Found (r:Data) (_s:Vec) (p:Axis) (i j:Pos):Prop :=
   (∃ a,i=ix a∧j=spare∧r.D a p≠0 ∧ ∀ l,r.e l=oneCorrection r.D (r.syn l) p a) ∨
   ∃ a b,i=ix a∧j=ix b∧a≠b∧r.S={a,b}
variable {r} {s:Vec} {p:Axis} {i j:Pos}
theorem no_lone (h:Active r s p) (hn : ∀ i,¬lone s p (r.D' i)) (a:Slot) :
    residual s p (r.D a)≠0:=by
  intro ha
  apply hn (ix a)
  rw [r.actual]
  exact ⟨ha,Support.single_first r.sep h.nonzero ha⟩
theorem twins (h:Active r s p) (hn : ∀ i,¬lone s p (r.D' i)) :
    ∃ i j,twin r s p i j:=by
  obtain ⟨l,hl⟩:=h.arises
  obtain ⟨a,b,hab,he⟩:=collision r.D (r.e l) ⟨_,r.sparse,r.inside l⟩ s hl p h.nonzero (no_lone h hn)
  have hn':ix a≠ix b:=fun h => hab (ix_inj h)
  rcases lt_or_gt_of_ne hn' with h₁|h₁
  · refine ⟨ix a,ix b,h₁,?_,?_⟩
    · rw [r.actual,score,Ne,norm_zero];exact no_lone h hn a
    · rw [r.actual,r.actual];exact he
  · refine ⟨ix b,ix a,h₁,?_,?_⟩
    · rw [r.actual,score,Ne,norm_zero];exact no_lone h hn b
    · rw [r.actual,r.actual];exact he.symm
theorem recover_pair (h:Active r s p) (hn : ∀ i,¬lone s p (r.D' i))
    (ht:twin r s p i j):Found r s p i j:=by
  have real (i:Pos) (hi:score s p (r.D' i)≠0) : ∃ j,ix j=i:=by
    apply r.lifted;intro h0; apply hi
    rw [h0,score,res0,norm_zero]
  obtain ⟨a,rfl⟩:=real i ht.2.1
  obtain ⟨b,rfl⟩:=real j (ht.2.2 ▸ ht.2.1)
  have he:=ht.2.2
  rw [r.actual,r.actual] at he
  have hab:a≠b:=fun he => ht.1.ne (congrArg ix he)
  obtain ⟨l,hl⟩:=h.arises
  exact .inr ⟨a,b,rfl,rfl,hab,Support.pair r.sep r.sparse (r.inside l)
    hl h.nonzero (no_lone h hn) hab he⟩
theorem marked (h:Active r s p) (hi:lone s p (r.D' i)) :
    ∃ a,ix a=i∧a∈r.S∧res s p (r.D a)=0:=by
  obtain ⟨a,rfl⟩:=r.lifted (show r.D' i≠0 from fun he => hi.2 (congrFun he p))
  rw [r.actual] at hi
  obtain ⟨l,hl⟩:=h.arises
  exact ⟨a,rfl,(Support.single r.sep r.sparse (r.inside l) hl h.nonzero hi.1).2,hi.1⟩
theorem recover_lone (h:Active r s p) (hi:lone s p (r.D' i))
    (hz : ∀ l,score s p (r.syn l)=0):Found r s p i spare:=by
  obtain ⟨a,rfl,_,ha⟩:=marked h hi
  exact .inl ⟨a,rfl,rfl,Support.single_first r.sep h.nonzero ha,fun l =>
    Support.no_second r.sep r.sparse h.nonzero ha (r.inside l) ((norm_zero _).mp (hz l))⟩
theorem match_found (h:Active r s p) (hi:lone s p (r.D' i))
    {l:Lanes} (hz:score s p (r.syn l)≠0) :
    ∃ j,score s p (r.D' j)=score s p (r.syn l):=by
  obtain ⟨a,_,hm,ha⟩:=marked h hi
  obtain ⟨b,_,_,_,hb⟩:=Support.second_exists r.sparse hm ha (r.inside l)
    (mt (norm_zero _).mpr hz)
  exact ⟨ix b,by rw [r.actual];exact hb.symm⟩
theorem recover_match (h:Active r s p) (hi:lone s p (r.D' i))
    {l:Lanes} (hz:score s p (r.syn l)≠0)
    (hm:score s p (r.D' j)=score s p (r.syn l)):Found r s p i j:=by
  obtain ⟨a,rfl,ha,hh⟩:=marked h hi
  obtain ⟨b,rfl⟩:=r.lifted (show r.D' j≠0 from fun he =>
      hz (hm.symm.trans (by rw [he,score,res0,norm_zero])))
  rw [r.actual] at hm
  obtain ⟨hne,he⟩:=Support.second r.sep r.sparse h.nonzero ha hh (r.inside l)
    (mt (norm_zero _).mpr hz) hm.symm
  exact .inr ⟨a,b,rfl,rfl,hne,he⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepair
section SourceOrdinaryKSRepairBase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
abbrev Code:=List Op
def op (x:XOp) (d a b:Nat):Op := .block [.op x d a b]
def const (d v:Nat):Op := .block [.const d (toWord v)]
def cp (d a:Nat):=op .xor d a 3015
def plus (d a b:Nat):=op .add d a b
def inc (d:Nat):=plus d d 3006
def run (I:Array Word) (c:Code) (s:St):=c.foldl (fun u p => semXIR I p.ir u) s
def flat:Op→Code
  | .seq p q => flat p ++ flat q
  | .block ps => ps.map (fun x => Op.block [x])
  | p => [p]
variable {I:Array Word} {s u v:St} {M N:Mem} {W X:Nat→Prop}
theorem append (I:Array Word) (a b:Code) (s:St) :
    run I (a++b) s=run I b (run I a s):=List.foldl_append
theorem flat_eq (I:Array Word) (p:Op) (s:St) :
    semXIR I p.ir s=run I (flat p) s:=by
  induction p generalizing s with
  | seq a b h g => rw [flat,append,← h,←g];rfl
  | block ps => induction ps generalizing s with
    | nil => rfl
    | cons p ps ih => exact ih (semXIR I (.blk [p]) s)
  | _ => rfl
def Room (M:Mem):=Inv M∧2^34≤M.size
structure Good (M:Mem):Prop where
  inv:Inv M
  room:2^34≤M.size
  one:rd M 3006=1
  a:rd M 3007=31
  b:rd M 3008=33
  pol:rd M 3009=0x1a7bf2cb9
  bar:rd M 3010=0x1d5971e68
  zero:rd M 3015=0
  half:rd M 3016=32
  five:rd M 5205=5
  width:rd M 5212=12
  rhs:rd M 6100=toWord rhsBase
  stride:rd M 6116=48
def protectedReg (i:Nat):Prop:=i=3006∨i=3007∨i=3008∨i=3009 ∨
  i=3010∨i=3015∨i=3016∨i=5205∨i=5212∨i=6100∨i=6116
def Keep (M N:Mem) (W:Nat→Prop) :=
  ∀ i,256≤ i → ¬ W i→ rd N i=rd M i
structure Shift (M N:Mem) (W:Nat→Prop):Prop where
  ok:Good N
  frame:Keep M N W
theorem Good.extend (h:Good M) (hi:Inv N) (hz:N.size=M.size) (hf:Keep M N W)
    (hw : ∀ i,protectedReg i → ¬ W i):Shift M N W:=by
  refine ⟨?_,hf⟩
  have he (i:Nat) (hi:protectedReg i):=hf i (by unfold protectedReg at hi;omega) (hw i hi)
  refine ⟨hi,hz.symm ▸ h.room,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [he _ (by simp +decide [protectedReg])] <;> first | rfl | simp only [h.one,h.a,h.b,h.pol,h.bar,h.zero,
      h.half,h.five,h.width,h.rhs,h.stride]
theorem Shift.merge {O:Mem} {Y:Nat→Prop} (a:Shift M N W) (b:Shift N O X)
    (h : ∀ i,W i∨X i→Y i):Shift M O Y :=
  ⟨b.ok,fun i hi hy => (b.frame i hi fun hx => hy (h i (.inr hx))).trans
    (a.frame i hi fun hw => hy (h i (.inl hw)))⟩
def Read (w:Word) (x:H):=w.toNat < 2^32∧eval32 w=embed x
def Row (M:Mem) (a:Nat) (x:Vec) := ∀ j:Axis,Read (rd M (a+j.val)) (x j)
theorem Read.uniq {x y:H} {a b:Word} (ha:Read a x) (hb:Read b y) :
    a=b↔x=y :=
  ⟨fun h => embed.injective (ha.2.symm.trans ((congrArg eval32 h).trans hb.2)),
   fun h => eval32_injective ha.1 hb.1 (ha.2.trans ((congrArg embed h).trans hb.2.symm))⟩
theorem read_zero:Read 0 0:=⟨by decide,eval32_zero.trans (map_zero embed).symm⟩
theorem Read.zero {x:H} {a:Word} (ha:Read a x):a=0↔x=0:=ha.uniq read_zero
theorem Read.mul {x y:H} {a b:Word} (ha:Read a x) (hb:Read b y) :
    Read (mul32 a b) (x*y):=by
  obtain ⟨hh,he⟩:=mul_correct ha.1 hb.1
  exact ⟨hh,he.trans (by rw [ha.2,hb.2,map_mul])⟩
theorem Read.inv {x:H} {a:Word} (ha:Read a x) :
    Read (inv32 a) (x⁻¹):=by
  obtain ⟨hh,he⟩:=inv_correct ha.1
  exact ⟨hh,he.trans (by rw [ha.2,map_inv₀])⟩
theorem Read.sub {x y:H} {a b:Word} (ha:Read a x) (hb:Read b y) :
    Read (a ^^^ b) (x-y):=by
  refine ⟨by rw [BitVec.toNat_xor];exact Nat.xor_lt_two_pow ha.1 hb.1,?_⟩
  rw [eval32_xor,ha.2,hb.2,map_sub,sub_eq_add_neg,
    neg_eq_of_add_eq_zero_left (Quad.Tasks.OuterSetup.Geometry.EC.twice (embed y))]
theorem Row.move {a:Nat} {x:Vec} (h:Row M a x)
    (he : ∀ i,a≤ i→i < a+12→ rd N i=rd M i):Row N a x:=by
  intro j
  rw [he _ (Nat.le_add_right _ _) (by lia)]
  exact h j
theorem size_run (I:Array Word) (c:Code) (s:St):(run I c s).M.size=s.M.size:=by
  induction c generalizing s with
  | nil => rfl
  | cons p ps ih => exact (ih (semXIR I p.ir s)).trans (size_sem ..)
theorem run_inv {c:Code} (h:Inv s.M) (hw:c.all (fun x => x.check 200)=true) :
    Inv (run I c s).M:=by
  induction c generalizing s with
  | nil => exact h
  | cons a b ih =>
    rw [List.all_cons,Bool.and_eq_true] at hw
    exact ih (inv_sem I (Op.valid hw.1).wf h) hw.2
theorem shifted {c:Code} (h:Good s.M) (hw:c.all (fun x => x.check 200)=true)
    (hf:Keep s.M (run I c s).M W) (hp : ∀ i,protectedReg i → ¬ W i) :
    Shift s.M (run I c s).M W:=h.extend (run_inv h.inv hw) (size_run ..) hf hp
def step (I:Array Word) (p:Op) (s:St):=semXIR I p.ir s
theorem step_run (I:Array Word) (p:Op) (s:St) :
    step I p s=run I (flat p) s:=flat_eq ..
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairBase
section SourceOrdinaryKSRepairMul
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair Lvm6.FD
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
def mulC (d a b:Nat):Code :=
 [op .clmul d a b,op .shr 6066 d 3007,op .clmul 6066 6066 3010,
  op .shr 6066 6066 3008,op .clmul 6066 6066 3009,op .xor d d 6066]
def free (d:Nat):=5300≤d∧d < 6000
theorem mul_spec (h:Good s.M) (hd:free d) :
    let u:=run I (mulC d a b) s
    Shift s.M u.M (fun i => i=d∨i=6066) ∧
      rd u.M d=mul32 (rd s.M a) (rd s.M b):=by
  have hs:=h.room
  unfold free at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp +decide [mulC,op,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,mulC,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg; intro i hi;omega
  · simp only [run,mulC,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run]
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
       [rd_set_self,rd_set_ne,h.a,h.b,h.pol,h.bar]
    rfl
theorem same (h:Good M) (hi:Inv N) (hz:N.size=M.size)
    (hf : ∀ i,256≤ i→ rd N i=rd M i):Good N :=
  (h.extend (W:=fun _ => False) hi hz (fun i hi _ => hf i hi) (fun _ _ h => h)).ok
def consts (i:Nat):=i < 256∨protectedReg i
theorem loop {c:Nat} {p:Op} (h:Good s.M)
    (hc:4 < c) (hc':c < 256) (hne:n≠c) (hk:k < 2^64)
    (hn:rd s.M n=toWord k) (R:Nat→Mem→Prop)
    (move : ∀ j M N,(∀ i,256≤ i→ rd N i=rd M i)→R j M→R j N)
    (initialPhase:R 0 s.M)
    (go : ∀ j (u:St),j < k→Good u.M→R j u.M →
      Good (step I p u).M∧R (j+1) (step I p u).M) :
    Good (step I (.repeatK c n k p) s).M∧R k (step I (.repeatK c n k p) s).M:=by
  let U:=fun j (M:Mem) => Good M∧R j M
  have hh:=loopK_run I p.ir (fun j s => U j s.M) s h.inv hc hc' hne hn hk
  apply hh
  · have fixed (i:Nat) (hi:256≤ i) :
        rd (entryK c n (toWord k) s.M) i=rd s.M i :=
      entryK_frame _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hc' hi)) (by unfold cTmp;exact Bounds.apart hi)
    exact ⟨same h (inv_entryK h.inv hc) (size_entryK ..) fixed,move _ _ _ fixed initialPhase⟩
  · rintro j u hj ⟨hu,hr⟩
    obtain ⟨hv,hs⟩:=go _ _ hj hu hr
    have fixed (i:Nat) (hi:256≤ i) :
        rd (decS c (step I p u)).M i=rd (step I p u).M i:=rd_decS (Nat.ne_of_lt (Nat.lt_of_lt_of_le hc' hi)) _
    exact ⟨same hv (inv_decS hv.inv (Nat.le_of_lt hc)) (size_decS ..) fixed,move _ _ _ fixed hs⟩
theorem run_repeat {c n k:Nat} {p:Op} :
    run I [.repeatK c n k p] s=step I (.repeatK c n k p) s:=rfl
def invBody (a d:Nat):Op := .block [
  .op .clmul d d d,.op .shr 6066 d 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,
  .op .clmul 6066 6066 3009,.op .xor d d 6066,
  .op .clmul d d a,.op .shr 6066 d 3007,.op .clmul 6066 6066 3010,.op .shr 6066 6066 3008,
  .op .clmul 6066 6066 3009,.op .xor d d 6066,.op .sub 6056 6056 3006]
def invStart (d a:Nat):=[cp d a,const 6056 30]
def invC (d a:Nat):Code :=
  invStart d a ++ [.repeatK 205 6056 30 (invBody a d)] ++ mulC d d d
def IW (d i:Nat):=i=d∨i=6056∨i=6066
theorem inv_start (h:Good s.M) (hd:free d) :
    let u:=run I (invStart d a) s
    Shift s.M u.M (IW d)∧rd u.M d=rd s.M a∧rd u.M 6056=toWord 30:=by
  have hs:=h.room
  unfold free at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp +decide [invStart,op,cp,const,Op.check,Prim.dst,hd']
    · intro i hi hn;unfold IW at hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,invStart,cp,const,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg IW;intro i hi;omega
  · simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [run,invStart,cp,const,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
       runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval,
       and_true]
    exact BitVec.xor_zero
attribute [local irreducible] semXIR
theorem inv_body (h:Good s.M) (hd:free d) (ha:free a) (hne:a≠d) :
    let u:=step I (invBody a d) s
    Shift s.M u.M (IW d) ∧
      rd u.M d=mul32 (mul32 (rd s.M d) (rd s.M d)) (rd s.M a):=by
  have he:flat (invBody a d)=mulC d d d ++ mulC d d a ++ [op .sub 6056 6056 3006]:=rfl
  let u:=run I (mulC d d d) s
  let v:=run I (mulC d d a) u
  obtain ⟨hu,h₁⟩:=mul_spec (I:=I) (a:=d) (b:=d) h hd
  obtain ⟨hv,h₂⟩:=mul_spec (I:=I) (a:=d) (b:=a) hu.ok hd
  have hz:Shift v.M (run I [op .sub 6056 6056 3006] v).M (fun i => i=6056):=by
    apply shifted hv.ok (by decide)
    · intro i _ hi; simp (disch:=first | decide | exact Ne.symm hi | (intro eq;apply hi;rw [← eq];decide) | omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro i hi;rintro rfl;revert hi;decide
  unfold free at hd ha
  rw [step_run,he,append,append]
  refine ⟨(hu.merge hv (Y:=IW d) (by unfold IW;intro;lia)).merge hz
    (by unfold IW;intro;lia),?_⟩
  have hd':rd v.M d=_:=h₂
  rw [hz.frame _ (Nat.le_trans (by decide) hd.1) (Nat.ne_of_lt (Nat.lt_trans hd.2 (by decide))),hd',h₁,hu.frame _ (Nat.le_trans (by decide) ha.1) (by lia)]
theorem inv_spec (h:Good s.M) (hd:free d) (ha:free a) (hne:a≠d) :
    let u:=run I (invC d a) s
    Shift s.M u.M (IW d)∧rd u.M d=inv32 (rd s.M a):=by
  let u:=run I (invStart d a) s
  let v:=step I (.repeatK 205 6056 30 (invBody a d)) u
  obtain ⟨hu,h₁,h₂⟩:=inv_start (I:=I) (a:=a) h hd
  let R:=fun (j:Nat) (M:Mem) => Keep s.M M (IW d)∧rd M d=power32 (rd s.M a) j
  have hh:Good v.M∧R 30 v.M:=by
    apply loop hu.ok (by decide) (by decide) (by decide) (by decide) h₂
    · rintro j M N hf ⟨hkeep,hval⟩
      exact ⟨fun i hi hn => (hf i hi).trans (hkeep i hi hn),
        (hf _ (by unfold free at hd;exact Nat.le_trans (by decide) hd.1)).trans hval⟩
    · exact ⟨hu.frame,h₁⟩
    · rintro j t hj ht ⟨hkeep,hval⟩
      obtain ⟨hv,hv'⟩:=inv_body (I:=I) ht hd ha hne
      refine ⟨hv.ok,(Shift.merge (M:=s.M) (N:=t.M) (Y:=IW d)
        ⟨ht,hkeep⟩ hv (fun _ h => h.elim id id)).frame,?_⟩
      rw [hv',hval,hkeep _ (by unfold free at ha;exact Nat.le_trans (by decide) ha.1)
        (by unfold IW;unfold free at ha;lia),power32]
  obtain ⟨hv,h₃,h₄⟩:=hh
  obtain ⟨hw,h₅⟩:=mul_spec (I:=I) (a:=d) (b:=d) hv hd
  rw [invC,append,append,run_repeat]
  exact ⟨(Shift.merge ⟨hv,h₃⟩ hw (by unfold IW;intro;lia)),h₅.trans
    (by rw [h₄];rfl)⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairMul
section SourceOrdinaryKSRepairVec
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
def many (f:Nat→Code):Nat→Code
| 0 => []
| n+1 => many f n ++ f n
def readers (d:Nat):=many (fun j => [.load (d+j) 5532,inc 5532])
def readC (a d:Nat):=[cp 5532 a] ++ readers d 12
theorem read_iter (h:Good s.M) (hd:d=5370∨d=5600)
    (hu:65536≤addr) (hu':addr+12 < 2^34)
    (hp:rd s.M 5532=toWord addr) (hn:n≤12) :
    let u:=run I (readers d n) s
    Shift s.M u.M (fun i => i=5532∨d≤ i∧i < d+n) ∧
    rd u.M 5532=toWord (addr+n) ∧
    ∀ j < n,rd u.M (d+j)=rd s.M (addr+j):=by
  induction n with
  | zero => exact ⟨⟨h,fun _ _ _ => rfl⟩,hp,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨hh,he,hg⟩:=ih (by lia)
    let t:=run I (readers d n) s
    let p:Code:=[.load (d+n) 5532,inc 5532]
    have hb:Shift t.M (run I p t).M (fun i => i=d+n∨i=5532):=by
      apply shifted hh.ok
      · have hd':Op.available (d+n)=true:=by unfold Op.available;exact decide_eq_true (by lia)
        simp +decide [p,inc,plus,op,Op.check,Prim.dst,hd']
      · intro i hi hx
        simp (disch:=first | decide | exact Ne.symm hx | (intro eq;apply hx;rw [← eq];decide) | omega) only [run,p,inc,plus,op,List.foldl_cons,List.foldl_nil,
          Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
      · unfold protectedReg;intro;omega
    have hsize:=hh.ok.room
    have hh':rd t.M 5532=toWord (addr+n):=he
    have ho:=hh.ok.one
    change rd t.M _=_ at ho
    simp only [show readers d (n+1)=readers d n ++ p from rfl,append]
    refine ⟨hh.merge hb (by intro;lia),?_,?_⟩
    · change rd (run I p t).M _=_
      change 2^34≤t.M.size at hsize
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [run,p,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
          runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hh',ho,XOp.eval]
      rw [← Nat.add_assoc];exact toWord_add _ 1
    · intro j hj
      by_cases hje:j=n
      · subst j
        change rd (run I p t).M _=_
        change 2^34≤t.M.size at hsize
        simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
          [run,p,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
            runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hh',toNat_toWord]
        exact hh.frame _ (Nat.le_trans (by decide) (Bounds.step hu)) (by lia)
      · exact (hb.frame _ (by lia) (by lia)).trans (hg _ (by lia))
theorem read_spec {x:Vec} (h:Good s.M) (hd:d=5370∨d=5600)
    (hu:65536≤addr) (hu':addr+12 < 2^34)
    (hp:rd s.M a=toWord addr) (hx:Row s.M addr x) :
    let u:=run I (readC a d) s
    Shift s.M u.M (fun i => i=5532∨d≤ i∧i < d+12)∧Row u.M d x:=by
  let t:=run I [cp 5532 a] s
  have hh:Shift s.M t.M (fun i => i=5532):=by
    apply shifted h (by simp +decide [cp,op,Op.check,Prim.dst])
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,cp,op,List.foldl_cons,List.foldl_nil,
          Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  have ht:rd t.M 5532=toWord addr:=by
    have hs:=h.room
    simp (disch:=refine Bounds.below hs ?_;decide) only [t,run,cp,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_self,h.zero,XOp.eval,hp]
    exact BitVec.xor_zero
  obtain ⟨hf,_,hr⟩:=read_iter (I:=I) hh.ok hd hu hu' ht (le_refl 12)
  rw [readC,append]
  refine ⟨hh.merge hf (by intro;lia),?_⟩
  intro j
  rw [hr _ j.isLt,hh.frame _ (Nat.le_trans (by decide) (Bounds.step hu)) (Bounds.above (Bounds.step hu))]
  exact hx j
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairVec
section SourceOrdinaryKSRepairPick
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
def check (j:Axis):Op :=
  .branch (5600+j.val) (.block [.const 5512 (toWord j.val),.op .xor 5529 (5600+j.val) 3015]) z2
def picks:List Axis→Code
| [] => [const 5529 0]
| j::js => picks js ++ [check j]
def PW (i:Nat):=i=5512∨i=5529
def select (x:Vec) (js:List Axis):=js.find? (fun j => decide (x j≠0))
theorem skip (h:Good s.M):step I z2 s=s:=by
  have hs:=h.room
  simp only [step,z2,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,h.zero,XOp.eval]
  rw [show (rd s.M 6017 ^^^ 0)=rd s.M 6017 from BitVec.xor_zero]
  rw [set_rd_self]
theorem branch_zero {p q:Op} (h:rd s.M i=0) :
    run I [.branch i p q] s=step I q s:=by
  simp only [run,List.foldl_cons,List.foldl_nil,step,Op.ir,semXIR,h,ite_true]
theorem branch_set {p q:Op} (h:rd s.M i≠0) :
    run I [.branch i p q] s=step I p s:=by
  simp only [run,List.foldl_cons,List.foldl_nil,step,Op.ir,semXIR,h,ite_false]
theorem pick_one {j:Axis} (h:Good s.M) (he:rd s.M (5600+j.val)≠0) :
    let u:=run I [check j] s
    Shift s.M u.M PW∧rd u.M 5512=toWord j.val∧rd u.M 5529=rd s.M (5600+j.val):=by
  have hs:=h.room
  constructor
  · apply shifted h (by simp +decide [check,z2,Op.check,Op.available,Prim.dst])
    intro i hi hn; unfold PW at hn
    rw [check,branch_set he]
    simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [step,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    unfold protectedReg PW;intro;omega
  · rw [check,branch_set he]
    simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [step,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,XOp.eval,true_and]
    exact BitVec.xor_zero
def Picked (M N:Mem) (x:Vec) (js:List Axis):Prop :=
   Shift M N PW ∧
   match select x js with
   | none => rd N 5529=0∧rd N 5512=rd M 5512
   | some j => rd N 5529=rd M (5600+j.val)∧rd N 5512=toWord j.val
theorem pick_spec {x:Vec} (h:Good s.M) (hx:Row s.M 5600 x) (js:List Axis) :
    Picked s.M (run I (picks js) s).M x js:=by
  induction js with
  | nil =>
    have hs:=h.room
    constructor
    · apply shifted h (by decide)
      · intro i hi hn; unfold PW at hn
        simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,picks,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
      unfold PW protectedReg;intro;omega
    change rd (run I (picks []) s).M 5529=0∧_
    simp (disch:=first | decide | (refine Nat.lt_of_lt_of_le ?_ hs;decide)) only [run,picks,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,toWord_zero',and_self]
  | cons j js ih =>
    obtain ⟨hs,ht⟩:=ih
    have hj:=hs.frame (5600+j.val) (Bounds.step (by decide)) (by unfold PW;lia)
    rw [picks,append]
    by_cases hz:x j=0
    · have h0:=hj.trans ((hx j).zero.mpr hz)
      rw [check,branch_zero h0,skip hs.ok]
      simp only [Picked,select,List.find?_cons,hz,ne_eq,not_true_eq_false,decide_false]
      exact ⟨hs,ht⟩
    · obtain ⟨hu,hp,hr⟩:=pick_one (I:=I) (j:=j) hs.ok
        (fun h0 => hz ((hx j).zero.mp (hj.symm.trans h0)))
      simp only [Picked,select,List.find?_cons,hz,ne_eq,not_false_eq_true,decide_true]
      exact ⟨hs.merge hu (fun _ h => h.elim id id),hr.trans hj,hp⟩
def choose:=picks (List.finRange 12)
theorem choose_spec {x:Vec} (h:Good s.M) (hx:Row s.M 5600 x) :
    let u:=run I choose s
    Shift s.M u.M PW∧Read (rd u.M 5529) (unit x) ∧
    (x=0→ rd u.M 5512=rd s.M 5512) ∧
    (x≠0 → ∃ j:Axis,rd u.M 5512=toWord j.val∧unit x=x j):=by
  obtain ⟨hs,ht⟩:=pick_spec (I:=I) h hx (List.finRange 12)
  unfold choose
  unfold select at ht
  unfold unit lead
  cases he:(List.finRange 12).find? (fun j => decide (x j≠0)) with
  | none =>
    rw [he] at ht
    exact ⟨hs,ht.1.symm ▸ read_zero,fun _ => ht.2,fun hx => (hx (lead_none he)).elim⟩
  | some j =>
    rw [he] at ht
    have hn:x j≠0:=lead_nonzero he
    refine ⟨hs,?_,fun h0 => (hn (congrFun h0 j)).elim,fun _ => ⟨j,ht.2,rfl⟩⟩
    rw [ht.1];exact hx j
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairPick
section SourceOrdinaryKSRepairBatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
def zone (i:Nat):=i=5537∨i=6066
def VW (n i:Nat):=zone i∨5600≤ i∧i < 5600+n
def batch (mix:Bool) (j:Nat):Code :=
 if mix then mulC 5537 5517 (5370+j) ++ [op .xor (5600+j) (5600+j) 5537]
 else mulC (5600+j) (5600+j) 5513
theorem xor_spec (h:Good s.M) (hd:free d) :
    let u:=run I [op .xor d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=(rd s.M a ^^^ rd s.M b):=by
  have hs:=h.room
  unfold free at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp [op,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg; intro i hi;omega
  · simp (disch:=first | decide | omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_self,XOp.eval]
def rowResult (mix:Bool) (M:Mem) (j:Nat):Word :=
 if mix then rd M (5600+j) ^^^ mul32 (rd M 5517) (rd M (5370+j))
 else mul32 (rd M (5600+j)) (rd M 5513)
theorem single_spec (mix:Bool) (h:Good s.M) (hj:j < 12) :
    let u:=run I (batch mix j) s
    Shift s.M u.M (fun i => zone i∨i=5600+j)∧rd u.M (5600+j)=rowResult mix s.M j:=by
  cases mix
  · obtain ⟨hh,he⟩:=mul_spec (I:=I) (a:=5600+j) (b:=5513) h
      (show free (5600+j) from by unfold free;lia)
    exact ⟨⟨hh.ok,fun i hi hx => hh.frame i hi (by unfold zone at hx;lia)⟩,he⟩
  · obtain ⟨hh,he⟩:=mul_spec (I:=I) (a:=5517) (b:=5370+j) h (d:=5537) (by unfold free;decide)
    obtain ⟨hv,hv'⟩:=xor_spec (I:=I) (a:=5600+j) (b:=5537) hh.ok
      (show free (5600+j) from by unfold free;lia)
    simp only [batch,ite_true,append,rowResult]
    refine ⟨hh.merge hv (by unfold zone;intro;lia),hv'.trans ?_⟩
    rw [hh.frame _ (Bounds.step (by decide)) (by lia),he]
theorem many_spec (mix:Bool) (h:Good s.M) (hn:n≤12) :
    let u:=run I (many (batch mix) n) s
    Shift s.M u.M (VW n) ∧ ∀ j < n,rd u.M (5600+j)=rowResult mix s.M j:=by
  induction n with
  | zero => exact ⟨⟨h,fun _ _ _ => rfl⟩,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨hu,he⟩:=ih (by lia)
    obtain ⟨hv,hv'⟩:=single_spec (I:=I) mix hu.ok (show n < 12 from hn)
    simp only [many,append]
    refine ⟨hu.merge hv (by simp only [VW,zone];intro i hi;lia),?_⟩
    intro j hj
    by_cases heq:j=n
    · subst j; rw [hv']
      unfold rowResult
      rw [hu.frame (5600+n) (Bounds.step (by decide)) (by unfold VW zone;lia),hu.frame 5517 (by decide) (by unfold VW zone;lia),
        hu.frame (5370+n) (Bounds.step (by decide)) (by unfold VW zone;lia),hu.frame 5513 (by decide) (by unfold VW zone;lia)]
    exact (hv.frame _ (Bounds.step (by decide)) (by unfold zone;lia)).trans (he _ (by lia))
theorem residual_spec {x y:Vec} (h:Good s.M) (hx:Row s.M 5600 x)
    (hy:Row s.M 5370 y) {p:Axis} (hp:Read (rd s.M 5517) (x p / y p)) :
    let u:=run I (many (batch true) 12) s
    Shift s.M u.M (VW 12)∧Row u.M 5600 (res y p x):=by
  obtain ⟨hr,he⟩:=many_spec (I:=I) true h (le_refl 12)
  refine ⟨hr,fun j => ?_⟩
  rw [he _ j.isLt]
  exact (hx j).sub (hp.mul (hy j))
theorem scale_spec {x:Vec} (h:Good s.M) (hx:Row s.M 5600 x)
    (hp:Read (rd s.M 5513) (unit x)⁻¹) :
    let u:=run I (many (batch false) 12) s
    Shift s.M u.M (VW 12)∧Row u.M 5600 (normCol x):=by
  obtain ⟨hr,he⟩:=many_spec (I:=I) false h (le_refl 12)
  refine ⟨hr,fun j => ?_⟩
  rw [he _ j.isLt,normCol,div_eq_mul_inv]
  exact (hx j).mul hp
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairBatch
section SourceOrdinaryKSRepairNorm
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {p:Axis} {x y:Vec}
def readOffset (d a b:Nat):Code:=[plus 5532 a b,.load d 5532]
theorem read_offset (h:Good s.M) (hd:free d)
    (ha:rd s.M a=toWord addr) (hb:rd s.M b=toWord j) (hu:addr+j < 2^34)
    (hm:addr≥65536) :
    let u:=run I (readOffset d a b) s
    Shift s.M u.M (fun i => i=5532∨i=d)∧rd u.M d=rd s.M (addr+j):=by
  have hs:=h.room
  unfold free at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp +decide [readOffset,plus,op,Op.check,Prim.dst,hd']
    · intro i _ hi
      simp (disch:=first | decide | exact Ne.symm hi | (intro eq;apply hi;rw [← eq];decide) | omega) only [run,readOffset,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
     [run,readOffset,op,plus,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,ha,hb,XOp.eval,toWord_add,toNat_toWord]
def ratio:=readOffset 5504 5506 5503 ++ mulC 5517 5504 5505
def RW (i:Nat):=i=5532∨i=5504∨i=5517∨i=6066
structure Ready (M:Mem) (y:Vec) (p:Axis):Prop where
  pivot:rd M 5503=toWord p.val
  inv:Read (rd M 5505) (y p)⁻¹
  row:Row M 5370 y
theorem Ready.move (hr:Ready M y p) (hf : ∀ i,i=5503∨i=5505∨5370≤ i∧i < 5382→ rd N i=rd M i) :
    Ready N y p:=⟨(hf _ (by decide)).trans hr.pivot,by rw [hf _ (by decide)];exact hr.inv,
      hr.row.move (fun _ _ _ => hf _ (by lia))⟩
theorem ratio_spec (h:Good s.M) (hr:Ready s.M y p)
    (ht:rd s.M 5506=toWord addr) (hu:addr+12 < 2^34) (hm:addr≥65536)
    (hx:Row s.M addr x) :
    let u:=run I ratio s
    Shift s.M u.M RW∧Read (rd u.M 5504) (x p)∧Read (rd u.M 5517) (x p / y p):=by
  obtain ⟨hh,h₀⟩:=read_offset (d:=5504) (I:=I) h (by unfold free;decide)
    ht hr.pivot (by lia) hm
  obtain ⟨hv,hv'⟩:=mul_spec (I:=I) (a:=5504) (b:=5505) (d:=5517) hh.ok (by unfold free;decide)
  simp only [ratio,append]
  refine ⟨hh.merge hv (by unfold RW;intro;lia),?_,?_⟩
  · rw [hv.frame _ (by decide) (by decide),h₀];exact hx p
  · rw [hv',h₀,hh.frame _ (by decide) (by decide),div_eq_mul_inv];exact (hx p).mul hr.inv
def normalize:=readC 5506 5600 ++ ratio ++ many (batch true) 12 ++ choose ++
  invC 5513 5529 ++ many (batch false) 12
def NW (i:Nat):=i=5532∨i=5504∨i=5517∨i=6066 ∨
   i=5537∨i=5512∨i=5529∨i=5513∨i=6056∨5600≤ i∧i < 5612
theorem unit_iff (x:Vec):unit x=0↔x=0:=by
  constructor
  · exact fun h => by_contra (fun hn => unit_ne hn h)
  rintro rfl
  unfold unit;cases lead (0:Vec) <;> rfl
theorem normalize_spec (h:Good s.M) (hr:Ready s.M y p)
    (ht:rd s.M 5506=toWord addr) (hu:addr+12 < 2^34) (hm:addr≥65536)
    (hx:Row s.M addr x) :
    let u:=run I normalize s
    Shift s.M u.M NW∧Row u.M 5600 (score y p x) ∧
      (rd u.M 5529=0↔score y p x=0)∧(rd u.M 5504=0↔x p=0):=by
  obtain ⟨h1,h1'⟩:=read_spec (I:=I) (d:=5600) h (.inr rfl) hm hu ht hx
  obtain ⟨h2,h2',h2''⟩:=ratio_spec (I:=I) h1.ok
    (hr.move (fun _ _ => h1.frame _ (by lia) (by lia)))
    ((h1.frame _ (by decide) (by decide)).trans ht) hu hm
    (hx.move (fun _ _ _ => h1.frame _ (by lia) (by lia)))
  obtain ⟨h3,h3'⟩:=residual_spec (I:=I) h2.ok
    (h1'.move (fun _ _ _ => h2.frame _ (by lia) (by unfold RW;lia)))
    (hr.row.move (fun _ _ _ => (h2.frame _ (by lia) (by unfold RW;lia)).trans
      (h1.frame _ (by lia) (by lia)))) h2''
  obtain ⟨h4,h4',_,_⟩:=choose_spec (I:=I) h3.ok h3'
  obtain ⟨h5,he⟩:=inv_spec (I:=I) (d:=5513) (a:=5529) h4.ok
    (by unfold free;decide) (by unfold free;decide) (by decide)
  have hinv:=h4'.inv
  rw [← he] at hinv
  obtain ⟨h6,h6'⟩:=scale_spec (I:=I) h5.ok (h3'.move
    (fun _ _ _ => (h5.frame _ (by lia) (by unfold IW;lia)).trans
      (h4.frame _ (by lia) (by unfold PW;lia)))) hinv
  simp only [normalize,append]
  refine ⟨⟨h6.ok,?_⟩,h6',?_,?_⟩
  · intro i hi hn
    unfold NW at hn
    exact (h6.frame i hi (by unfold VW zone;lia)).trans ((h5.frame i hi
      (by unfold IW;lia)).trans ((h4.frame i hi (by unfold PW;lia)).trans
      ((h3.frame i hi (by unfold VW zone;lia)).trans ((h2.frame i hi
      (by unfold RW;lia)).trans (h1.frame i hi (by lia))))))
  · rw [h6.frame _ (by decide) (by unfold VW zone;decide),h5.frame _ (by decide)
      (by unfold IW;decide),h4'.zero,unit_iff,score,norm_zero]
  · rw [h6.frame _ (by decide) (by unfold VW zone;decide),h5.frame _ (by decide)
      (by unfold IW;decide),h4.frame _ (by decide) (by unfold PW;decide),
      h3.frame _ (by decide) (by unfold VW zone;decide),h2'.zero]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairNorm
section SourceOrdinaryKSRepairPack
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
abbrev Half:=Fin 6
def word (x:H):=toWord (lift.symm x).val
theorem word_read (x:H):Read (word x) x:=by
  have h:(lift.symm x).val < 2^64:=(lift.symm x).isLt.trans_le (by decide)
  refine ⟨by rw [word,toNat_toWord h];exact (lift.symm x).isLt,?_⟩
  rw [eval32,word,toNat_toWord h]
  exact congrArg embed (lift.apply_symm_apply x)
theorem Read.word_eq {w:Word} (h:Read w x):w=word x:=(h.uniq (word_read x)).mpr rfl
theorem Row.word_eq {v:Vec} (h:Row M a v) (j:Axis):rd M (a+j.val)=word (v j) :=
  (h j).word_eq
theorem high_part {x y:Word} (hx:x.toNat < 2^32) (hy:y.toNat < 2^32) :
    packed x y >>> 32=y:=by
  apply BitVec.eq_of_toNat_eq
  rw [packed,shr_xor,BitVec.toNat_xor,BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt hx,Nat.xor_zero]
  rw [Nat.mod_eq_of_lt (by lia),Nat.mul_div_cancel _ (by decide)]
theorem packed_inj {a b c d:H} (h:packed (word a) (word b)=packed (word c) (word d)) :
    a=c∧b=d:=by
  have hh:=congrArg (fun x:Word => x >>> 32) h
  rw [high_part (word_read a).1 (word_read b).1,high_part (word_read c).1 (word_read d).1] at hh
  obtain rfl:=((word_read b).uniq (word_read d)).mp hh
  have ha:=congrArg (fun x:Word => (word b <<< 32) ^^^ x) h
  simp only [packed,←BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at ha
  exact ⟨((word_read a).uniq (word_read c)).mp ha,rfl⟩
def key (v:Vec) (j:Half) :=
  packed (word (v ⟨2*j.val,by lia⟩)) (word (v ⟨2*j.val+1,by lia⟩))
theorem key_inj:Function.Injective key:=by
  intro v w h
  funext k
  let j:Half:=⟨k.val / 2,by lia⟩
  have hh:=packed_inj (congrFun h j)
  by_cases ht:k.val % 2=0
  · rw [show k=⟨2*j.val,by lia⟩ from Fin.ext (by dsimp [j];lia)]
    exact hh.1
  rw [show k=⟨2*j.val+1,by lia⟩ from Fin.ext (by dsimp [j];lia)]
  exact hh.2
theorem key_zero:key 0=0:=by
  funext j; simp only [key,Pi.zero_apply,← read_zero.word_eq];rfl
def Packed (M:Mem) (a:Nat) (v:Vec) := ∀ j:Half,rd M (a+j.val)=key v j
theorem Packed.move {v:Vec} (h:Packed M a v)
    (he : ∀ i,a≤ i→i < a+6→ rd N i=rd M i):Packed N a v:=by
  intro j
  rw [he _ (Nat.le_add_right _ _) (by lia),h]
theorem Packed.agree {v w:Vec} (h:Packed M a v) (h':Packed M b w) :
    (∀ j < 6,rd M (a+j)=rd M (b+j))↔v=w:=by
  constructor
  · intro he
    apply key_inj;funext j
    exact (h j).symm.trans ((he _ j.isLt).trans (h' j))
  rintro rfl j hj
  exact (h ⟨j,hj⟩).trans (h' ⟨j,hj⟩).symm
theorem Packed.null {v:Vec} (h:Packed M a v) :
    (∀ j < 6,rd M (a+j)=0)↔v=0:=by
  constructor
  · intro he
    apply key_inj;funext j
    exact (h j).symm.trans ((he _ j.isLt).trans (congrFun key_zero j).symm)
  rintro rfl j hj
  exact (h ⟨j,hj⟩).trans (congrFun key_zero _)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairPack
section SourceOrdinaryKSRepairWrite
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {x:Vec}
def emit (j d:Nat):=[op .shl 6052 (5600+2*j+1) 3016,op .xor d 6052 (5600+2*j)]
def saveOne (j:Nat):=emit j (5385+j)
def storeOne (j:Nat):=emit j 6052 ++ [Op.store 5317 6052,inc 5317]
theorem emit_spec {j:Half} (h:Good s.M) (hd:d=6052∨d=5385+j.val)
    (hx:Row s.M 5600 x) :
    let u:=run I (emit j.val d) s
    Shift s.M u.M (fun i => i=6052∨i=d)∧rd u.M d=key x j:=by
  have hs:=h.room
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp +decide [emit,op,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,emit,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg; intro i hi;omega
  · simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
       [run,emit,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_self,rd_set_ne,h.half]
    rw [show 5600+2*j.val+1=5600+(2*j.val+1) by lia,
      hx.word_eq ⟨2*j.val+1,by lia⟩,hx.word_eq ⟨2*j.val,by lia⟩]
    rfl
theorem store_spec (h:Good s.M) (hp:rd s.M 5317=toWord a)
    (hl:65536≤a) (hu:a < 2^34) :
    let u:=run I [.store 5317 6052,inc 5317] s
    Shift s.M u.M (fun i => i=5317∨i=a) ∧
    rd u.M 5317=toWord (a+1)∧rd u.M a=rd s.M 6052:=by
  have hs:=h.room
  have hz (i:Nat) (hi:256≤ i):=rd_storeM h.inv (v:=6052) (i:=i)
    hp (by unfold regs;exact Nat.le_trans (by decide) hl) (Nat.lt_trans hu (by decide)) (Nat.lt_of_lt_of_le hu hs) (by decide) (by decide)
      (by unfold cTmp;exact Bounds.above hi)
  constructor
  · apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,hz,ite_false,show i≠a by lia]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set,size_storeM]);omega)) only
    [run,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
     Prim.run,rd_set_self,rd_set_ne,hz,ite_true,show 5317≠a by exact Bounds.apart hl,show 3006≠a by exact Bounds.apart hl,
     ite_false,hp,h.one,XOp.eval,and_true]
  exact toWord_add _ 1
theorem write_iter (h:Good s.M) (hp:rd s.M 5317=toWord a)
    (hl:65536≤a) (hu:a+6 < 2^34) (hx:Row s.M 5600 x) (hn:n≤6) :
    let u:=run I (many storeOne n) s
    Shift s.M u.M (fun i => i=6052∨i=5317∨a≤ i∧i < a+n) ∧
      rd u.M 5317=toWord (a+n) ∧ ∀ j:Half,j.val < n→ rd u.M (a+j.val)=key x j:=by
  induction n with
  | zero => exact ⟨⟨h,fun _ _ _ => rfl⟩,hp,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h₀,hp₀,hv₀⟩:=ih (by lia)
    obtain ⟨h₁,hv₁⟩:=emit_spec (I:=I) (j:=⟨n,hn⟩) h₀.ok (d:=6052) (.inl rfl)
      (hx.move (fun _ _ _ => h₀.frame _ (by lia) (by lia)))
    obtain ⟨h₂,hp₂,hv₂⟩:=store_spec (I:=I) h₁.ok
      ((h₁.frame _ (by decide) (by decide)).trans hp₀) (Bounds.step hl) (by lia)
    simp only [many,storeOne,append]
    refine ⟨⟨h₂.ok,fun i hi hx => (h₂.frame i hi (by lia)).trans
      ((h₁.frame i hi (by lia)).trans (h₀.frame i hi (by lia)))⟩,?_,?_⟩
    · rw [← Nat.add_assoc];exact hp₂
    intro j hj
    by_cases he:j.val=n
    · have eq:j=⟨n,hn⟩:=Fin.ext he
      rw [eq]; exact hv₂.trans hv₁
    exact (h₂.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by lia)).trans
      ((h₁.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by lia)).trans (hv₀ j (by lia)))
theorem save_iter (h:Good s.M) (hx:Row s.M 5600 x) (hn:n≤6) :
    let u:=run I (many saveOne n) s
    Shift s.M u.M (fun i => i=6052∨5385≤ i∧i < 5385+n) ∧
      ∀ j:Half,j.val < n→ rd u.M (5385+j.val)=key x j:=by
  induction n with
  | zero => exact ⟨⟨h,fun _ _ _ => rfl⟩,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h₀,hv₀⟩:=ih (by lia)
    obtain ⟨h₁,hv₁⟩:=emit_spec (I:=I) (j:=⟨n,hn⟩) h₀.ok (d:=5385+n) (.inr rfl)
      (hx.move (fun _ _ _ => h₀.frame _ (by lia) (by lia)))
    simp only [many,saveOne,append]
    refine ⟨h₀.merge h₁ (by intro;lia),?_⟩
    intro j hj
    by_cases he:j.val=n
    · have eq:j=⟨n,hn⟩:=Fin.ext he
      rw [eq];exact hv₁
    exact (h₁.frame _ (Bounds.step (by decide)) (by lia)).trans (hv₀ j (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairWrite
section SourceOrdinaryKSRepairMatch
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {x y:Vec}
def diffOne (j:Nat):Code :=
  [.load 6052 5316,op .xor 6052 6052 (5385+j),op .or 5124 5124 6052,inc 5316]
def diffC (n:Nat):=[const 5124 0] ++ many diffOne n
def loadOne (j:Nat):Code :=
  [.load (5385+j) 5506,op .or 5529 5529 (5385+j),inc 5506]
def loadC (n:Nat):=[const 5529 0] ++ many loadOne n
def DW (i:Nat):=i=5124∨i=5316∨i=6052
def LW (n i:Nat):=i=5529∨i=5506∨5385≤ i∧i < 5385+n
theorem diff_one (h:Good s.M) (hp:rd s.M 5316=toWord a)
    (hl:65536≤a) (hu:a < 2^34) (hj:j < 6) :
    let u:=run I (diffOne j) s
    Shift s.M u.M DW∧rd u.M 5316=toWord (a+1) ∧
    (rd u.M 5124=0↔rd s.M 5124=0∧rd s.M a=rd s.M (5385+j)):=by
  have hs:=h.room
  constructor
  · apply shifted h (by simp +decide [diffOne,inc,plus,op,Op.check,Prim.dst])
    · intro i hi hn;unfold DW at hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,diffOne,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg DW;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [run,diffOne,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
       runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hp,h.one,XOp.eval,toNat_toWord]
  exact ⟨toWord_add _ 1,BitVec.or_eq_zero_iff.trans (and_congr_right
    (fun _ => BitVec.xor_eq_zero_iff))⟩
theorem load_one (h:Good s.M) (hp:rd s.M 5506=toWord a)
    (hl:65536≤a) (hu:a < 2^34) (hj:j < 6) :
    let u:=run I (loadOne j) s
    Shift s.M u.M (fun i => i=5506∨i=5529∨i=5385+j) ∧
    rd u.M 5506=toWord (a+1)∧rd u.M (5385+j)=rd s.M a ∧
    (rd u.M 5529=0↔rd s.M 5529=0∧rd s.M a=0):=by
  have hs:=h.room
  constructor
  · apply shifted h
    · have hd:Op.available (5385+j)=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp +decide [loadOne,inc,plus,op,Op.check,hd,Prim.dst]
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,loadOne,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
      [run,loadOne,inc,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
       runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,hp,h.one,XOp.eval,toNat_toWord,true_and]
  exact ⟨toWord_add _ 1,BitVec.or_eq_zero_iff⟩
theorem cst (h:Good s.M) (hd:d=5124∨d=5529∨d=5509∨d=5512∨d=5507) :
    let u:=run I [const d n] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord n:=by
  have hs:=h.room
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available; exact decide_eq_true (by omega)
      simp [const,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
     runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
theorem diff_iter (h:Good s.M) (hp:rd s.M 5316=toWord a)
    (hl:65536≤a) (hu:a+6 < 2^34) (hn:n≤6) :
    let u:=run I (diffC n) s
    Shift s.M u.M DW∧rd u.M 5316=toWord (a+n) ∧
      (rd u.M 5124=0 ↔ ∀ j < n,rd s.M (a+j)=rd s.M (5385+j)):=by
  induction n with
  | zero =>
    obtain ⟨hh,he⟩:=cst (I:=I) (n:=0) (d:=5124) h (.inl rfl)
    exact ⟨⟨hh.ok,fun i hi hn => hh.frame _ hi (by unfold DW at hn;lia)⟩,
      (hh.frame _ (by decide) (by decide)).trans hp,⟨fun _ j hj => (Nat.not_lt_zero _ hj).elim,fun _ => he⟩⟩
  | succ n ih =>
    obtain ⟨h₀,hp₀,hv₀⟩:=ih (by lia)
    obtain ⟨h₁,hp₁,hv₁⟩:=diff_one (I:=I) h₀.ok hp₀ (Bounds.step hl) (by lia)
      (show n < 6 from hn)
    rw [show diffC (n+1)=diffC n ++ diffOne n from (List.append_assoc ..).symm,append]
    refine ⟨h₀.merge h₁ (fun _ h => h.elim id id),?_,?_⟩
    · rw [← Nat.add_assoc];exact hp₁
    rw [hv₁,hv₀,h₀.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold DW;lia),
      h₀.frame _ (Bounds.step (by decide)) (by unfold DW;lia),Nat.forall_lt_succ_right]
theorem load_iter (h:Good s.M) (hp:rd s.M 5506=toWord a)
    (hl:65536≤a) (hu:a+6 < 2^34) (hn:n≤6) :
    let u:=run I (loadC n) s
    Shift s.M u.M (LW n)∧rd u.M 5506=toWord (a+n) ∧
      (rd u.M 5529=0 ↔ ∀ j < n,rd s.M (a+j)=0) ∧
      ∀ j < n,rd u.M (5385+j)=rd s.M (a+j):=by
  induction n with
  | zero =>
    obtain ⟨hh,he⟩:=cst (I:=I) (n:=0) (d:=5529) h (.inr (.inl rfl))
    exact ⟨⟨hh.ok,fun i hi hn => hh.frame _ hi (by unfold LW at hn;lia)⟩,
      (hh.frame _ (by decide) (by decide)).trans hp,⟨fun _ j hj => (Nat.not_lt_zero _ hj).elim,fun _ => he⟩,
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ n ih =>
    obtain ⟨h₀,hp₀,hv₀,hb₀⟩:=ih (by lia)
    obtain ⟨h₁,hp₁,hb₁,hv₁⟩:=load_one (I:=I) h₀.ok hp₀ (Bounds.step hl) (by lia)
      (show n < 6 from hn)
    rw [show loadC (n+1)=loadC n ++ loadOne n from (List.append_assoc ..).symm,append]
    refine ⟨h₀.merge h₁ (by unfold LW;intro;lia),?_,?_,?_⟩
    · rw [← Nat.add_assoc];exact hp₁
    · rw [hv₁,hv₀,h₀.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold LW;lia),Nat.forall_lt_succ_right]
    intro j hj
    by_cases he:j=n
    · subst j; exact hb₁.trans (h₀.frame _ (Nat.le_trans (by decide) (Bounds.step hl)) (by unfold LW;lia))
    exact (h₁.frame _ (Bounds.step (by decide)) (by lia)).trans (hb₀ j (by lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairMatch
section SourceOrdinaryKSRepairStage
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
def ds:=9942597632
def synd:=9946791936
def keys:=9948889088
def Scratch (i:Nat):=(5300≤ i∧i < 6000)∨i=5003∨i=5124∨i=6017∨(6052≤ i∧i < 6100)
def Writes (i:Nat):=Scratch i∨keys≤ i∧i < keys+6*84192
def Table (r:Data) (M:Mem):Prop :=
   (∀ i:Pos,Row M (ds+12*i.val) (r.D' i)) ∧
   (∀ l:Lanes,Row M (synd+12*l.val) (r.syn l))
def Grid (r:Data) (M:Mem) (x:Vec) (p:Axis) (n:Nat):Prop :=
  ∀ i:Pos,i.val < n→Packed M (keys+6*i.val) (score x p (r.D' i))
def Match (r:Data) (M:Mem) (x:Vec) (p:Axis):Prop :=
  ∃ i j:Pos,rd M 5501=toWord i.val∧rd M 5502=toWord j.val∧Found r x p i j
variable {r:Data} {x:Vec} {p:Axis}
theorem Table.next (h:Table r M) (hf:Keep M N Writes):Table r N:=by
  constructor
  · intro i
    apply (h.1 i).move
    intro j hi hj
    exact hf _ (by unfold ds at *;lia) (by unfold Writes Scratch keys;unfold ds at *;lia)
  · intro i
    apply (h.2 i).move
    intro j hi hj
    exact hf _ (by unfold synd at *;lia) (by unfold Writes Scratch keys;unfold synd at *;lia)
theorem Grid.next (h:Grid r M x p n) (hf:Keep M N Scratch):Grid r N x p n :=
  fun i hi => (h i hi).move (fun j hj _ => hf _ (by unfold keys at hj;lia)
    (by unfold Scratch;unfold keys at hj;lia))
theorem Keep.wide (hf:Keep M N Scratch):Keep M N Writes :=
  fun i hi hh => hf i hi (fun h => hh (.inl h))
theorem Keep.add {O:Mem} (h:Keep M N W) (g:Keep N O W):Keep M O W :=
  fun i hi hn => (g i hi hn).trans (h i hi hn)
theorem Keep.simple (h:Keep M N W) (h' : ∀ i,W i→X i):Keep M N X :=
  fun i hi hn => h i hi (mt (h' _) hn)
theorem advance (h:Good s.M) (hd:d=5506∨d=5322∨d=5303) (hb:b=3006∨b=5212) :
    let u:=run I [plus d d b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=rd s.M d + rd s.M b:=by
  have hs:=h.room
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp [plus,op,Op.check,Prim.dst,hd']
    · intro i _ hi
      simp (disch:=first | decide | exact Ne.symm hi | (intro eq;apply hi;rw [← eq];decide) | omega) only [run,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | omega) only [run,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
     runPrims_cons,runPrims_nil,Prim.run,rd_set_self,XOp.eval]
theorem move_ptr (h:Good s.M) (ha:rd s.M 5506=toWord a) :
    let u:=run I [plus 5506 5506 5212] s
    Shift s.M u.M (fun i => i=5506)∧rd u.M 5506=toWord (a+12):=by
  obtain ⟨hh,he⟩:=advance (I:=I) (d:=5506) (b:=5212) h (.inl rfl) (.inr rfl)
  exact ⟨hh,he.trans (by rw [ha,h.width];exact toWord_add _ 12)⟩
theorem move_idx (h:Good s.M) (hd:d=5322∨d=5303) (ha:rd s.M d=toWord a) :
    let u:=run I [inc d] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (a+1):=by
  obtain ⟨hh,he⟩:=advance (I:=I) (d:=d) (b:=3006) h (.inr hd) (.inl rfl)
  exact ⟨hh,he.trans (by rw [ha,h.one];exact toWord_add _ 1)⟩
def First (r:Data) (M:Mem) (n:Nat):Prop :=
    (rd M 5507=0∧rd M 5500=toWord synd ∧ ∀ l:Lanes,l.val < n→ r.syn l=0) ∨
    (rd M 5507≠0 ∧ ∃ (l:Lanes) (p:Axis),rd M 5503=toWord p.val ∧
       rd M 5500=toWord (synd+12*l.val)∧Read (rd M 5504) (r.syn l p)∧r.syn l p≠0)
theorem First.move (h:First r M n) (hf : ∀ i,5500≤ i→i≤5507→i≠5506→ rd N i=rd M i) :
    First r N n:=by
  simp (disch:=decide) only [First,hf]
  exact h
def headMore:=[.branch 5529 z14 z2,plus 5506 5506 5212,.branch 5529 z15 z2]
def initCode:=[const 5500 synd,const 5503 0,const 5504 0,const 5506 synd,const 5507 0,const 5302 75]
theorem headMore_zero (h:Good s.M) (hz:rd s.M 5529=0)
    (ha:rd s.M 5506=toWord a) :
    let u:=run I headMore s
    Shift s.M u.M (fun i => i=5506)∧rd u.M 5506=toWord (a+12):=by
  obtain ⟨hh,he⟩:=move_ptr (I:=I) h ha
  rw [show headMore=[.branch 5529 z14 z2] ++ [plus 5506 5506 5212] ++ [.branch 5529 z15 z2]
    from rfl,append,append,branch_zero hz,skip h,
    branch_zero ((hh.frame _ (by decide) (by decide)).trans hz),skip hh.ok]
  exact ⟨hh,he⟩
def firstW (i:Nat):=i=5506∨i=5507∨i=5503∨i=5500∨i=5504
theorem headMore_live (h:Good s.M) (hz:rd s.M 5529≠0)
    (ha:rd s.M 5506=toWord a) :
    let u:=run I headMore s
    Shift s.M u.M firstW∧rd u.M 5506=toWord (a+12)∧rd u.M 5507≠0 ∧
      rd u.M 5503=rd s.M 5512∧rd u.M 5500=toWord a∧rd u.M 5504=rd s.M 5529:=by
  have hs:=h.room
  have he:run I headMore s =
      run I [cp 5503 5512,cp 5500 5506,cp 5504 5529,plus 5506 5506 5212,const 5507 1] s:=by
    have h1:rd (run I [cp 5503 5512,cp 5500 5506,cp 5504 5529,plus 5506 5506 5212] s).M 5529≠0:=by
      simp (disch:=decide) only [run,cp,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,hz,ne_eq,not_false_eq_true]
    rw [show headMore=[.branch 5529 z14 z2] ++ [plus 5506 5506 5212] ++ [.branch 5529 z15 z2]
     from rfl,append,append,branch_set hz]
    change run I [.branch 5529 z15 z2] (run I [cp 5503 5512,cp 5500 5506,cp 5504 5529,plus 5506 5506 5212] s)=_
    rw [branch_set h1];rfl
  rw [he]
  have h0 (x:Word):XOp.xor.eval x 0=x:=BitVec.xor_zero
  constructor
  · apply shifted h (by decide)
    · intro i hi hn;unfold firstW at hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,const,cp,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg firstW;intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [run,const,cp,plus,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
     runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,h0,h.width,ha]
  refine ⟨toWord_add _ 12,by decide,?_,?_,?_⟩ <;> trivial
theorem head_16:flat z16=readC 5506 5600 ++ choose ++ headMore:=by rfl
theorem head_21:flat z21=normalize ++ [.branch 5529 z2 z20] ++ many storeOne 6 ++
    [plus 5506 5506 5212] ++ [inc 5322]:=by rfl
theorem head_23:flat z23=normalize ++ [.branch 5529 z22 z2] ++ [plus 5506 5506 5212]:=by rfl
theorem head_25:flat z25=diffC 6 ++ [.branch 5124 z2 z24] ++ [inc 5322]:=by rfl
theorem head_30:flat z30=diffC 6 ++ [.branch 5124 z2 z29] ++ [inc 5303]:=by rfl
theorem head_32:flat z32=loadC 6 ++ [.branch 5529 z31 z2] ++ [inc 5322]:=by rfl
theorem iterate {c:Nat} {p:Op} (h:Good s.M)
    (hc:4 < c) (hc':c < 256) (hne:n≠c) (hk:k < 2^64)
    (hn:rd s.M n=toWord k) (R:Nat→Mem→Prop)
    (move : ∀ j M N,(∀ i,256≤ i→ rd N i=rd M i)→R j M→R j N)
    (initialPhase:R 0 s.M)
    (go : ∀ j (u:St),j < k→Shift s.M u.M W→R j u.M →
      Shift u.M (step I p u).M W∧R (j+1) (step I p u).M) :
    Shift s.M (step I (.repeatK c n k p) s).M W∧R k (step I (.repeatK c n k p) s).M:=by
  let Q:=fun j M => Keep s.M M W∧R j M
  have hh:Good (step I (.repeatK c n k p) s).M∧Q k (step I (.repeatK c n k p) s).M:=by
    apply loop h hc hc' hne hk hn
    · rintro j M N he ⟨hh,hj⟩
      exact ⟨fun i hi hn => (he _ hi).trans (hh i hi hn),move j M N he hj⟩
    · exact ⟨fun _ _ _ => rfl,initialPhase⟩
    · rintro j u hj hu ⟨hh,hj'⟩
      obtain ⟨hv,hv'⟩:=go j u hj ⟨hu,hh⟩ hj'
      exact ⟨hv.ok,hh.add hv.frame,hv'⟩
  exact ⟨⟨hh.1,hh.2.1⟩,hh.2.2⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairStage
section SourceOrdinaryKSRepairFirst
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
def Tmp (i:Nat):=(5300≤ i∧i < 6000)∨i=5003∨i=5124∨i=6017∨(6052≤ i∧i < 6100)
theorem tidy {c:Code} (h:Good s.M) (hw:c.all (fun x => x.check 200)=true)
    (hf:Keep s.M (run I c s).M Tmp):Shift s.M (run I c s).M Scratch :=
  ⟨(shifted h hw hf (by unfold Tmp protectedReg;intro;omega)).ok,
    hf.simple (by unfold Tmp Scratch;intro;lia)⟩
theorem first_step (h:Good s.M) (ht:Table r s.M) (ha:rd s.M 5506=toWord (synd+12*n))
    (hr:First r s.M n) (hn:n < 75) :
    let u:=step I z16 s
    Shift s.M u.M Scratch∧rd u.M 5506=toWord (synd+12*(n+1))∧First r u.M (n+1):=by
  let l:Lanes:=⟨n,hn⟩
  obtain ⟨h1,he⟩:=read_spec (I:=I) (d:=5600) h (.inr rfl)
    (by unfold synd;exact Bounds.step (by decide)) (by unfold synd;lia) ha (ht.2 l)
  obtain ⟨h2,hv,_,hne⟩:=choose_spec (I:=I) h1.ok he
  have hh:=h1.merge h2 (Y:=fun i => i=5532∨i=5512∨i=5529∨5600≤ i∧i < 5612)
    (by unfold PW;intro;lia)
  have hp:=(hh.frame 5506 (by decide) (by decide)).trans ha
  rw [step_run,head_16,append,append,show synd + 12*(n+1)=synd + 12*n+12 by lia]
  by_cases hz:r.syn l=0
  · obtain ⟨h3,hp₃⟩:=headMore_zero (I:=I) h2.ok
      (hv.zero.mpr ((unit_iff _).mpr hz)) hp
    refine ⟨hh.merge h3 (by unfold Scratch;intro;lia),hp₃,?_⟩
    apply First.move (M:=s.M)
    · rcases hr with ⟨hr,hz',he'⟩|hr
      · refine .inl ⟨hr,hz',?_⟩
        intro j hj
        by_cases heq:j.val=n
        · rw [show j=l from Fin.ext heq];exact hz
        exact he' j (by lia)
      exact .inr hr
    intro i hi hj hk
    exact (h3.frame _ (Nat.le_trans (by decide) hi) hk).trans (hh.frame _ (Nat.le_trans (by decide) hi) (by lia))
  · obtain ⟨p,hp',hv'⟩:=hne hz
    have hu:=mt (unit_iff _).mp hz
    obtain ⟨h3,ha₃,hn₃,hp₃,hb₃,he₃⟩:=headMore_live (I:=I) h2.ok (mt hv.zero.mp hu) hp
    refine ⟨hh.merge h3 (by unfold Scratch firstW;intro;lia),ha₃,
      .inr ⟨hn₃,l,p,hp₃.trans hp',hb₃,?_,hv' ▸ hu⟩⟩
    rw [he₃,← hv'];exact hv
theorem first_init (h:Good s.M) (r:Data) :
    let u:=run I initCode s
    Shift s.M u.M Scratch∧rd u.M 5302=toWord 75∧rd u.M 5506=toWord (synd+12*0)∧First r u.M 0:=by
  have hs:=h.room
  refine ⟨?_,?_,?_,.inl ⟨?_,?_,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩⟩
  · apply tidy h (by decide)
    intro i hi hx;unfold Tmp at hx
    simp (disch:=first | decide | exact Ne.symm hx | (intro eq;apply hx;rw [← eq];decide) | omega) only [initCode,run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide))
    only [initCode,run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,Nat.mul_zero,Nat.add_zero,toWord_zero']
def firstCode:=initCode ++ [.repeatK 201 5302 75 z16]
theorem first_scan (h:Good s.M) (ht:Table r s.M) :
    let u:=run I firstCode s
    Shift s.M u.M Scratch∧First r u.M 75:=by
  obtain ⟨h1,hc,hp,hr⟩:=first_init (I:=I) h r
  let R (n:Nat) (M:Mem):=rd M 5506=toWord (synd+12*n)∧First r M n
  have he:=iterate (I:=I) (p:=z16) (W:=Scratch) (c:=201) h1.ok (by decide) (by decide)
    (by decide) (by decide) hc R (by
      rintro j M N h' ⟨hp',hr'⟩
      exact ⟨(h' _ (by decide)).trans hp',hr'.move (fun _ hi _ _ => h' _ (Nat.le_trans (by decide) hi))⟩)
    ⟨hp,hr⟩ (fun _ _ hj hh hq =>
      first_step hh.ok (ht.next (h1.frame.add hh.frame).wide) hq.1 hq.2 hj)
  rw [firstCode,append,run_repeat]
  exact ⟨⟨he.1.ok,h1.frame.add he.1.frame⟩,he.2.2⟩
def sampleCode:=readC 5500 5370 ++ invC 5505 5504
def before:=firstCode ++ sampleCode
def Started (r:Data) (M:Mem):Prop :=
  (rd M 5507=0 ∧ ∀ l,r.e l=0) ∨
  (rd M 5507≠0 ∧ ∃ (x:Vec) (p:Axis),Active r x p∧Ready M x p)
theorem begin_scan (h:Good s.M) (ht:Table r s.M) :
    let u:=run I before s
    Shift s.M u.M Scratch∧Started r u.M:=by
  obtain ⟨h1,hf⟩:=first_scan (I:=I) h ht
  have hs : ∃ l:Lanes,rd (run I firstCode s).M 5500=toWord (synd+12*l.val):=by
    rcases hf with ⟨_,hp,_⟩|⟨_,l,_,_,hp,_⟩
    · exact ⟨0,hp⟩
    exact ⟨l,hp⟩
  obtain ⟨l,hl⟩:=hs
  obtain ⟨h2,hx⟩:=read_spec (I:=I) (d:=5370) h1.ok (.inl rfl)
    (by unfold synd;exact Bounds.step (by decide)) (by unfold synd;lia) hl ((ht.next h1.frame.wide).2 l)
  obtain ⟨h3,hv⟩:=inv_spec (I:=I) (d:=5505) (a:=5504) h2.ok
    (by unfold free;decide) (by unfold free;decide) (by decide)
  rw [before,sampleCode,append,append]
  refine ⟨⟨h3.ok,h1.frame.add ((h2.frame.simple (X:=Scratch) (by unfold Scratch;intro;lia)).add
    (h3.frame.simple (by unfold IW Scratch;intro;lia)))⟩,?_⟩
  have h7:=(h3.frame 5507 (by decide) (by unfold IW;decide)).trans
    (h2.frame _ (by decide) (by decide))
  rcases hf with ⟨hz,_,h0⟩|⟨hz,l',p,hp,hl',hx',hn⟩
  · exact .inl ⟨h7.trans hz,fun l => Support.zero r.sep r.sparse (r.inside l) (h0 l l.isLt)⟩
  have he:=congrArg BitVec.toNat (hl.symm.trans hl')
  rw [toNat_toWord (by unfold synd;lia),toNat_toWord (by unfold synd;lia)] at he
  have hh:l'=l:=Fin.ext (by lia)
  subst l'
  refine .inr ⟨fun h => hz (h7.symm.trans h),r.syn l,p,⟨hn,⟨l,rfl⟩⟩,?_,?_,?_⟩
  · exact (h3.frame _ (by decide) (by unfold IW;decide)).trans ((h2.frame _ (by decide)
      (by decide)).trans hp)
  · rw [hv,h2.frame _ (by decide) (by decide)];exact hx'.inv
  exact hx.move (fun _ _ _ => h3.frame _ (by lia) (by unfold IW;lia))
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairFirst
section SourceOrdinaryKSRepairKeys
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
theorem stay (h:Good M) (W:Nat→Prop):Shift M M W:=⟨h,fun _ _ _ => rfl⟩
def pickLone:Code:=[.branch 5529 z2 z20]
def Tags (r:Data) (M:Mem) (x:Vec) (p:Axis) (n:Nat):Prop :=
  (rd M 5530=0 ∧ ∀ j:Pos,j.val < n → ¬lone x p (r.D' j)) ∨
  (rd M 5530≠0 ∧ ∃ j:Pos,rd M 5501=toWord j.val∧lone x p (r.D' j))
theorem Tags.move (ht:Tags r M x p n) (hf : ∀ i,i=5530∨i=5501→ rd N i=rd M i) :
    Tags r N x p n:=by simp (disch:=decide) only [Tags,hf];exact ht
theorem tag_yes (h:Good s.M) (i:Pos) (hi:rd s.M 5322=toWord i.val)
    (hz:rd s.M 5529=0) (hv:rd s.M 5504≠0) :
    let u:=run I pickLone s
    Shift s.M u.M (fun i => i=5501∨i=5530)∧rd u.M 5530≠0∧rd u.M 5501=toWord i.val:=by
  have hs:=h.room
  rw [pickLone,branch_zero hz,step_run _ z20,show flat z20=[.branch 5504 z19 z2] from rfl,
    branch_set hv,step_run]
  constructor
  · apply shifted h (by decide)
    · intro i hi hn
      rw [show flat z19=[cp 5501 5322,const 5530 1] from rfl]
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,const,cp,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    unfold protectedReg;intro;omega
  have h0 (x:Word):XOp.xor.eval x 0=x:=BitVec.xor_zero
  simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only [flat,z19,run,
    List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
    runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.zero,h0,hi,and_true]
  decide
theorem tag_step (h:Good s.M) (i:Pos) (hi:rd s.M 5322=toWord i.val)
    (hz:rd s.M 5529=0↔score x p (r.D' i)=0)
    (hv:rd s.M 5504=0↔r.D' i p=0) (ht:Tags r s.M x p i.val) :
    let u:=run I pickLone s
    Shift s.M u.M (fun i => i=5501∨i=5530)∧Tags r u.M x p (i.val+1):=by
  have he:lone x p (r.D' i)↔rd s.M 5529=0∧rd s.M 5504≠0:=by
    rw [hz,ne_eq,hv,lone,score,norm_zero]
  by_cases hs:lone x p (r.D' i)
  · obtain ⟨h₁,h₂,h₃⟩:=tag_yes (I:=I) h i hi (he.mp hs).1 (he.mp hs).2
    exact ⟨h₁,.inr ⟨h₂,i,h₃,hs⟩⟩
  have hn:run I pickLone s=s:=by
    by_cases hh:rd s.M 5529=0
    · have hh':rd s.M 5504=0:=by_contra fun hn => hs (he.mpr ⟨hh,hn⟩)
      rw [pickLone,branch_zero hh,step_run _ z20,show flat z20=[.branch 5504 z19 z2] from rfl,
        branch_zero hh',skip h]
    rw [pickLone,branch_set hh,skip h]
  rw [hn]
  refine ⟨stay h _,?_⟩
  rcases ht with ⟨h0,hj⟩ | ht
  · refine .inl ⟨h0,fun j hj' => ?_⟩
    by_cases hjj:j.val=i.val
    · rw [Fin.ext hjj];exact hs
    exact hj _ (by lia)
  exact .inr ht
structure Filling (r:Data) (x:Vec) (p:Axis) (n:Nat) (M:Mem):Prop where
  rd0:Ready M x p
  ptr:rd M 5506=toWord (ds+12*n)
  dest:rd M 5317=toWord (keys+6*n)
  idx:rd M 5322=toWord n
  spare:rd M 5502=toWord Cure.spare.val
  tags:Tags r M x p n
  grid:Grid r M x p n
theorem Filling.move (h:Filling r x p n M) (hf : ∀ i,256≤ i→ rd N i=rd M i) :
    Filling r x p n N :=
  ⟨h.rd0.move (fun _ _ => hf _ (by lia)),(hf _ (by decide)).trans h.ptr,
    (hf _ (by decide)).trans h.dest,(hf _ (by decide)).trans h.idx,(hf _ (by decide)).trans h.spare,
    h.tags.move (fun _ _ => hf _ (by lia)),h.grid.next (fun _ hi _ => hf _ hi)⟩
theorem fill_step (h:Good s.M) (ht:Table r s.M) (hf:Filling r x p n s.M)
    (hn:n < 84192) :
    Shift s.M (step I z21 s).M Writes∧Filling r x p (n+1) (step I z21 s).M:=by
  let j:Pos:=⟨n,hn⟩
  obtain ⟨h1,hv,hz,hp⟩:=normalize_spec (I:=I) h hf.rd0 hf.ptr
    (by unfold ds;lia) (by unfold ds;lia) (ht.1 j)
  obtain ⟨h2,hg⟩:=tag_step (I:=I) h1.ok j
    ((h1.frame _ (by decide) (by unfold NW;decide)).trans hf.idx) hz hp
    (hf.tags.move (fun _ _ => h1.frame _ (by lia) (by unfold NW;omega)))
  have h12:=h1.merge h2 (Y:=fun i => NW i∨i=5501∨i=5530) (fun _ h => h)
  obtain ⟨h3,hd,hkey⟩:=write_iter (I:=I) h2.ok
    ((h12.frame _ (by decide) (by unfold NW;decide)).trans hf.dest)
    (by unfold keys;exact Bounds.step (by decide)) (by unfold keys;lia)
    (hv.move (fun _ _ _ => h2.frame _ (by lia) (by lia))) (le_refl 6)
  have h123:=h12.merge h3 (Y:=fun i => NW i∨i=5501∨i=5530∨i=6052∨i=5317 ∨
    keys+6*n≤ i∧i < keys+6*n+6) (by intro;tauto)
  obtain ⟨h4,hptr⟩:=move_ptr (I:=I) h3.ok
    ((h123.frame _ (by decide) (by unfold NW keys;lia)).trans hf.ptr)
  obtain ⟨h5,hi⟩:=move_idx (I:=I) h4.ok (d:=5322) (.inl rfl)
    ((h4.frame _ (by decide) (by decide)).trans ((h123.frame _ (by decide)
      (by unfold NW keys;lia)).trans hf.idx))
  have h45:=h4.merge h5 (Y:=fun i => i=5506∨i=5322) (fun _ h => h)
  have h345:=h3.merge h45 (Y:=fun i => i=6052∨i=5317∨i=5506∨i=5322 ∨
    keys+6*n≤ i∧i < keys+6*n+6) (by intro;tauto)
  have hall:=h123.merge h45 (Y:=fun i => NW i∨i=5501∨i=5530∨i=6052∨i=5317 ∨
     i=5506∨i=5322∨keys+6*n≤ i∧i < keys+6*n+6) (by intro;tauto)
  rw [step_run,head_21,append,append,append,append]
  refine ⟨⟨h5.ok,hall.frame.simple (by unfold NW Writes Scratch;intro;omega)⟩,
    hf.rd0.move (fun _ _ => hall.frame _ (by lia) (by unfold NW keys;omega)),
    ?_,?_,hi,(hall.frame _ (by decide) (by unfold NW keys;lia)).trans hf.spare,
    hg.move (fun _ _ => h345.frame _ (by lia) (by unfold keys;lia)),?_⟩
  · rw [show ds+12*(n+1)=ds+12*n+12 by lia];exact (h5.frame _ (by decide) (by decide)).trans hptr
  · rw [show keys+6*(n+1)=keys+6*n+6 by lia];exact (h45.frame _ (by decide) (by decide)).trans hd
  intro i hi
  by_cases hi':i.val=n
  · have eq:i=j:=Fin.ext hi'
    rw [eq];apply Packed.move (M:=_)
    · exact fun k => hkey k k.isLt
    intro l hl hu
    exact h45.frame _ (by unfold keys at hl;lia) (by unfold keys at hl;lia)
  apply (hf.grid _ (by lia)).move
  intro l hl hu
  exact hall.frame _ (by unfold keys at hl;lia)
    (by unfold NW keys;unfold keys at hl hu;omega)
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairKeys
section SourceOrdinaryKSRepairGen
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
def keyInit:Code:=[const 5501 68095,const 5502 68095,const 5530 0,
      const 5322 0,const 5302 84192,const 5506 ds,const 5317 keys]
def keyCode:=keyInit ++ [.repeatK 201 5302 84192 z21]
abbrev EndState (r:Data) (x:Vec) (p:Axis):=Filling r x p 84192
theorem key_init (h:Good s.M) (hr:Ready s.M x p) :
    let u:=run I keyInit s
    Shift s.M u.M Scratch∧rd u.M 5302=toWord 84192∧Filling r x p 0 u.M:=by
  have hs:=h.room
  have hh:Shift s.M (run I keyInit s).M (fun i =>
      i=5501∨i=5502∨i=5530∨i=5322∨i=5302∨i=5506∨i=5317):=by
    apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [keyInit,run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  refine ⟨⟨hh.ok,hh.frame.simple (by unfold Scratch;intro;lia)⟩,?_,
    hr.move (fun _ _ => hh.frame _ (by lia) (by lia)),?_,?_,?_,?_,
    .inl ⟨?_,fun _ he => (Nat.not_lt_zero _ he).elim⟩,fun _ he => (Nat.not_lt_zero _ he).elim⟩
  all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide))
    only [keyInit,run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,
      runPrims_nil,Prim.run,rd_set_self,rd_set_ne,Nat.mul_zero,Nat.add_zero,toWord_zero',spare]
theorem key_scan (h:Good s.M) (ht:Table r s.M) (hr:Ready s.M x p) :
    let u:=run I keyCode s
    Shift s.M u.M Writes∧EndState r x p u.M:=by
  obtain ⟨h1,hc,hf⟩:=key_init (I:=I) (r:=r) h hr
  have he:=iterate (I:=I) (p:=z21) (W:=Writes) (c:=201) h1.ok (by decide) (by decide)
    (by decide) (by decide) hc (Filling r x p)
    (fun _ _ _ he h => h.move he) hf
    (fun _ _ hj hh hq => fill_step hh.ok (ht.next (h1.frame.wide.add hh.frame)) hq hj)
  rw [keyCode,append,run_repeat]
  exact ⟨⟨he.1.ok,h1.frame.wide.add he.1.frame⟩,he.2⟩
def Lock (r:Data) (x:Vec) (p:Axis) (M:Mem):Prop :=
    rd M 5503=toWord p.val∧Match r M x p
def Scan (r:Data) (x:Vec) (p:Axis) (M N:Mem) :=
    Shift M N Scratch∧Lock r x p N
def Assembler (M:Mem) (r:Data) (x:Vec) (p:Axis) (n:Nat) :=
   (rd M 5509=0 ∧ ∀ l:Lanes,l.val < n→score x p (r.syn l)=0) ∨
   (rd M 5509≠0 ∧ ∃ l:Lanes,score x p (r.syn l)≠0∧Packed M 5385 (score x p (r.syn l)))
theorem Assembler.move (h:Assembler M r x p n)
    (hf : ∀ i,i=5509∨5385≤ i∧i < 5391→ rd N i=rd M i):Assembler N r x p n:=by
  rcases h with ⟨h1,h2⟩|⟨h1,l,h2,h3⟩
  · exact .inl ⟨(hf _ (by decide)).trans h1,h2⟩
  exact .inr ⟨fun h => h1 ((hf _ (by decide)).symm.trans h),l,h2,
    h3.move (fun _ _ _ => hf _ (by lia))⟩
def SaveW (i:Nat):=i=5509∨i=6052∨5385≤ i∧i < 5391
theorem save_code (h:Good s.M) (hx:Row s.M 5600 x) :
    let u:=step I z22 s
    Shift s.M u.M SaveW∧rd u.M 5509≠0∧Packed u.M 5385 x:=by
  obtain ⟨h1,hs⟩:=cst (I:=I) (d:=5509) (n:=1) h (by decide)
  obtain ⟨h2,hp⟩:=save_iter (I:=I) h1.ok
    (hx.move (fun _ _ _ => h1.frame _ (by lia) (by lia))) (le_refl 6)
  rw [step_run,show flat z22=[const 5509 1] ++ many saveOne 6 from rfl,append]
  exact ⟨h1.merge h2 (by unfold SaveW;intro;lia),
    fun hz => (show toWord 1≠0 by decide) (hs.symm.trans
      ((h2.frame _ (by decide) (by decide)).symm.trans hz)),fun j => hp j j.isLt⟩
theorem save_next (h:Good s.M) (l:Lanes) (ha:Assembler s.M r x p l.val)
    (hz:rd s.M 5529=0↔score x p (r.syn l)=0)
    (hx:Row s.M 5600 (score x p (r.syn l))) :
    let u:=run I [.branch 5529 z22 z2] s
    Shift s.M u.M SaveW∧Assembler u.M r x p (l.val+1):=by
  by_cases hh:rd s.M 5529=0
  · rw [branch_zero hh,skip h]
    refine ⟨stay h _,?_⟩
    rcases ha with ⟨ha,he⟩|ha
    · refine .inl ⟨ha,fun i hi => ?_⟩
      by_cases heq:i.val=l.val
      · rw [Fin.ext heq];exact hz.mp hh
      exact he i (by lia)
    exact .inr ha
  rw [branch_set hh]
  obtain ⟨h1,h2,h3⟩:=save_code (I:=I) h hx
  exact ⟨h1,.inr ⟨h2,l,mt hz.mpr hh,h3⟩⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairGen
section SourceOrdinaryKSRepairCmp
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
def ctr (duo:Bool):=if duo then 5303 else 5322
def assignment (duo:Bool):=if duo then z29 else z24
def checkOp (duo:Bool):=if duo then z30 else z25
def CW (duo:Bool) (i:Nat):=DW i∨i=5003∨i=5502∨(duo=true∧i=5501)∨i=ctr duo
def allowed (duo:Bool) (i j:Pos):=duo=true→i < j
def accept (duo:Bool) (M:Mem) (i j:Pos) :=
   rd M 5502=toWord j.val∧(duo=true→ rd M 5501=toWord i.val)
def retain (duo:Bool) (M N:Mem) :=
   rd N 5502=rd M 5502∧(duo=true→ rd N 5501=rd M 5501)
def AW (duo:Bool) (k:Nat):=k=5003∨k=5502∨(duo=true∧k=5501)
variable {i j:Pos} {duo:Bool}
theorem assign_pair (h:Good s.M) (hi:rd s.M 5322=toWord i.val)
    (hj:rd s.M 5303=toWord j.val) :
    let u:=step I z29 s
    Shift s.M u.M (AW true) ∧
    ((i<j∧accept true u.M i j)∨(¬ i<j∧retain true s.M u.M)):=by
  let c:Code:=[op .ltu 5003 5322 5303]
  have hs:=h.room
  have h1:Shift s.M (run I c s).M (fun k => k=5003):=by
    apply shifted h (by decide)
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,c,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
        runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  have he:rd (run I c s).M 5003=if i < j then 1 else 0:=by
    simp (disch:=first | decide | omega) only [run,c,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
      runPrims_cons,runPrims_nil,Prim.run,rd_set_self,hi,hj,XOp.eval,BitVec.lt_def,toNat_toWord]
    rfl
  rw [step_run,show flat z29=c ++ [.branch 5003 z28 z2] by rfl,append]
  by_cases hh:i<j
  · rw [if_pos hh] at he
    rw [branch_set (by rw [he];decide),step_run]
    have hf:Shift (run I c s).M (run I (flat z28) (run I c s)).M (fun k => k=5501∨k=5502):=by
      apply shifted h1.ok (by decide)
      · intro i hi hn
        simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,flat,z28,List.map_cons,List.map_nil,List.foldl_cons,
          List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
      · unfold protectedReg;intro;omega
    refine ⟨h1.merge hf (by simp only [AW,true_and];intro;lia),.inl ⟨hh,?_⟩⟩
    have h0 (x:Word):XOp.xor.eval x 0=x:=BitVec.xor_zero
    have he1:=(h1.frame 5322 (by decide) (by decide)).trans hi
    have he2:=(h1.frame 5303 (by decide) (by decide)).trans hj
    have hp:=h1.ok.room
    generalize hu:run I c s=u at *
    simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hp;decide))) only
     [accept,run,flat,z28,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,
       Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h1.ok.zero,h0,he1,he2,
       implies_true,and_self]
  rw [if_neg hh] at he
  rw [branch_zero he,skip h1.ok]
  exact ⟨⟨h1.ok,h1.frame.simple (fun _ hx => .inl hx)⟩,.inr ⟨hh,h1.frame _ (by decide)
     (by decide),fun _ => h1.frame _ (by decide) (by decide)⟩⟩
theorem assign_one (h:Good s.M) (hj:rd s.M 5322=toWord j.val) :
    let u:=step I z24 s
    Shift s.M u.M (AW false)∧accept false u.M i j:=by
  rw [step_run,show flat z24=[cp 5502 5322] from rfl]
  obtain ⟨hh,he⟩:=xor_spec (I:=I) (a:=5322) (b:=3015) h (d:=5502) (by unfold free;decide)
  rw [h.zero,hj,show toWord j.val ^^^ (0:Word)=toWord j.val from BitVec.xor_zero] at he
  exact ⟨⟨hh.ok,hh.frame.simple (fun _ hx => .inr (.inl hx))⟩,he,fun he => by contradiction⟩
theorem decision (h:Good s.M) (hi:duo=true→ rd s.M 5322=toWord i.val)
    (hj:rd s.M (ctr duo)=toWord j.val) :
    let u:=run I [.branch 5124 z2 (assignment duo)] s
    Shift s.M u.M (AW duo) ∧
    ((rd s.M 5124=0∧allowed duo i j∧accept duo u.M i j) ∨
      (¬ (rd s.M 5124=0∧allowed duo i j)∧retain duo s.M u.M)):=by
  by_cases hz:rd s.M 5124=0
  · rw [branch_zero hz]
    cases duo with
    | true =>
      obtain ⟨hh,he⟩:=assign_pair (I:=I) (j:=j) h (hi rfl) hj
      rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
      · exact ⟨hh,.inl ⟨hz,fun _ => ha,hb⟩⟩
      exact ⟨hh,.inr ⟨fun h => ha (h.2 rfl),hb⟩⟩
    | false =>
      obtain ⟨hh,he⟩:=assign_one (I:=I) (i:=i) (j:=j) h hj
      exact ⟨hh,.inl ⟨hz,fun he => by contradiction,he⟩⟩
  rw [branch_set hz,skip h]
  exact ⟨stay h _,.inr ⟨fun h => hz h.1,rfl,fun _ => rfl⟩⟩
def eligible (r:Data) (x:Vec) (p:Axis) (duo:Bool) (i:Pos) (y:Vec) (j:Pos) :=
  score x p (r.D' j)=y∧allowed duo i j
theorem ctr_alts (duo:Bool):ctr duo=5322∨ctr duo=5303:=by cases duo <;> decide
theorem check_eq (duo:Bool):flat (checkOp duo) =
    diffC 6 ++ [.branch 5124 z2 (assignment duo)] ++ [inc (ctr duo)]:=by
  cases duo
  · exact head_25
  · exact head_30
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairCmp
section SourceOrdinaryKSRepairInner
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {duo:Bool} {y:Vec}
def Hit (r:Data) (x:Vec) (p:Axis) (duo:Bool) (i:Pos) (y:Vec) (M:Mem) (n:Nat) (N:Mem) :=
  (∃ j:Pos,eligible r x p duo i y j∧accept duo N i j) ∨
  ((∀ j:Pos,j.val < n → ¬eligible r x p duo i y j)∧retain duo M N)
def Searching (r:Data) (x:Vec) (p:Axis) (duo:Bool) (i:Pos) (y:Vec)
    (M:Mem) (n:Nat) (N:Mem) :=
  rd N 5316=toWord (keys+6*n)∧rd N (ctr duo)=toWord n∧Hit r x p duo i y M n N
theorem Searching.move (h:Searching r x p duo i y M n N) {O:Mem}
    (hf : ∀ i,256≤ i→ rd O i=rd N i):Searching r x p duo i y M n O:=by
  have:=ctr_alts duo
  simp (disch:=first | decide | omega) only [Searching,Hit,accept,retain,hf]
  exact h
theorem Hit.extend (hh:Hit r x p duo i y M j.val N)
    {O:Mem} (h:(eligible r x p duo i y j∧accept duo O i j) ∨
     (¬eligible r x p duo i y j∧retain duo N O)):Hit r x p duo i y M (j.val+1) O:=by
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact .inl ⟨j,ha,hb⟩
  rcases hh with ⟨k,hk,hu,hv⟩|⟨hk,hu,hv⟩
  · exact .inl ⟨k,hk,hb.1.trans hu,fun h => (hb.2 h).trans (hv h)⟩
  refine .inr ⟨?_,hb.1.trans hu,fun h => (hb.2 h).trans (hv h)⟩
  intro k hl
  by_cases hq:k.val=j.val
  · rw [Fin.ext hq];exact ha
  exact hk _ (by lia)
theorem check_step (h:Good s.M) (ht:Grid r s.M x p 84192) (hy:Packed s.M 5385 y)
    (hi:duo=true→ rd s.M 5322=toWord i.val)
    (hb:Searching r x p duo i y M n s.M) (hn:n < 84192) :
    let u:=step I (checkOp duo) s
    Shift s.M u.M (CW duo)∧Searching r x p duo i y M (n+1) u.M:=by
  let j:Pos:=⟨n,hn⟩
  have hc:=ctr_alts duo
  obtain ⟨hp,hj,hr⟩:=hb
  obtain ⟨h1,hp₁,he⟩:=diff_iter (I:=I) h hp (by unfold keys;exact Bounds.step (by decide)) (by unfold keys;omega)
    (le_refl 6)
  have hv:=he.trans ((ht j hn).agree hy)
  have hidx:=(h1.frame (ctr duo) (by omega) (by unfold DW;omega)).trans hj
  obtain ⟨h2,hf⟩:=decision (I:=I) (i:=i) (j:=j) h1.ok
    (fun h => (h1.frame _ (by decide) (by unfold DW;decide)).trans (hi h)) hidx
  obtain ⟨h3,hk⟩:=move_idx (I:=I) h2.ok hc
    ((h2.frame _ (by omega) (by unfold AW;omega)).trans hidx)
  rw [step_run,check_eq,append,append]
  refine ⟨(h1.merge h2 (Y:=fun k => DW k∨AW duo k) (fun _ h => h)).merge h3
    (by unfold CW AW;intro;tauto),?_,hk,Hit.extend (j:=j) hr ?_⟩
  · rw [show keys+6*(n+1)=keys+6*n+6 by omega]
    exact (h3.frame _ (by decide) (by omega)).trans
      ((h2.frame _ (by decide) (by unfold AW;omega)).trans hp₁)
  rw [hv] at hf
  rcases hf with ⟨hz,ha,hu,hv⟩ | ⟨hz,hu,hv⟩
  · exact .inl ⟨⟨hz,ha⟩,(h3.frame _ (by decide) (by omega)).trans hu,
      fun hh => (h3.frame _ (by decide) (by omega)).trans (hv hh)⟩
  exact .inr ⟨hz,(h3.frame _ (by decide) (by omega)).trans
     (hu.trans (h1.frame _ (by decide) (by unfold DW;decide))),
     fun h => (h3.frame _ (by decide) (by omega)).trans
       ((hv h).trans (h1.frame _ (by decide) (by unfold DW;decide)))⟩
def searchOp (duo:Bool):=if duo then z31 else z26
def setup (duo:Bool):Code:=if duo then [const 5316 keys,const 5303 0]
   else [const 5316 keys,const 5302 84192,const 5322 0]
def EW (duo:Bool) (i:Nat):=CW duo i∨(duo=false∧i=5302)
theorem search_init (h:Good s.M) (hh:duo=true→ rd s.M 5302=toWord 84192) :
    let u:=run I (setup duo) s
    Shift s.M u.M (fun i => i=5316∨i=ctr duo∨(duo=false∧i=5302)) ∧
    rd u.M 5316=toWord keys∧rd u.M (ctr duo)=toWord 0∧rd u.M 5302=toWord 84192:=by
  have hs:=h.room
  cases duo
  all_goals
    constructor
    · apply shifted h (by decide)
      · intro i hi hn
        simp only [ctr,ite_true,Bool.false_eq_true,ite_false,true_and] at hn
        simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [setup,ite_true,Bool.false_eq_true,ite_false,run,const,
          List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
      · simp only [ctr,ite_true,Bool.false_eq_true,ite_false,protectedReg];intro;omega
    simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [setup,ctr,ite_true,Bool.false_eq_true,ite_false,run,const,List.foldl_cons,
        List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,true_and]
  exact hh rfl
theorem search_done (h:Good s.M) (ht:Grid r s.M x p 84192) (hy:Packed s.M 5385 y)
    (hi:duo=true→ rd s.M 5322=toWord i.val)
    (hh:duo=true→ rd s.M 5302=toWord 84192) :
    let u:=step I (searchOp duo) s
    Shift s.M u.M (EW duo)∧Hit r x p duo i y s.M 84192 u.M:=by
  obtain ⟨h1,hp,hj,hc⟩:=search_init (I:=I) h hh
  let c:=if duo then 202 else 201
  have hctr:4 < c∧c < 256∧5302≠c:=by unfold c;split <;> decide
  have hct:=ctr_alts duo
  have q0:Searching r x p duo i y s.M 0 (run I (setup duo) s).M :=
    ⟨hp,hj,.inr ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,h1.frame _ (by decide) (by lia),
      fun _ => h1.frame _ (by decide) (by lia)⟩⟩
  have h2:=iterate (I:=I) (p:=checkOp duo) (W:=CW duo) (c:=c)
    h1.ok hctr.1 hctr.2.1 hctr.2.2 (by decide) hc (Searching r x p duo i y s.M)
    (fun _ _ _ he h => h.move he) q0 (by
      intro n u hn hu hv
      have hk:Keep s.M u.M Scratch:=(h1.frame.simple (X:=Scratch)
        (by unfold Scratch;intro;lia)).add (hu.frame.simple (by unfold CW DW Scratch;intro;lia))
      apply check_step hu.ok (ht.next hk)
        (hy.move (fun _ _ _ => (hu.frame _ (by lia) (by unfold CW DW;lia)).trans
          (h1.frame _ (by lia) (by lia)))) _ hv hn
      intro he
      have hc':ctr duo=5303:=by rw [he];rfl
      exact (hu.frame _ (by decide) (by unfold CW DW;lia)).trans
        ((h1.frame _ (by decide) (by lia)).trans (hi he)))
  have eq:flat (searchOp duo)=setup duo ++ [.repeatK c 5302 84192 (checkOp duo)] :=
    by cases duo <;> rfl
  rw [step_run,eq,append,run_repeat]
  exact ⟨h1.merge h2.1 (by unfold EW CW DW;intro;tauto),h2.2.2.2⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairInner
section SourceOrdinaryKSRepairOuter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i:Pos}
theorem Match.move (h:Match r M x p) (he : ∀ i,i=5501∨i=5502→ rd N i=rd M i) :
    Match r N x p:=by
  obtain ⟨i,j,hi,hj,hh⟩:=h
  exact ⟨i,j,(he _ (by decide)).trans hi,(he _ (by decide)).trans hj,hh⟩
def PairW (i:Nat):=Scratch i∧i≠5503∧i≠5302
def OuterRun (r:Data) (x:Vec) (p:Axis) (n:Nat) (M:Mem) :=
  rd M 5322=toWord n∧rd M 5506=toWord (keys+6*n)∧rd M 5302=toWord 84192 ∧
   (Match r M x p ∨ ∀ i:Pos,i.val < n → ∀ j,¬ twin r x p i j)
theorem OuterRun.move (h:OuterRun r x p n M) (hf : ∀ i,256≤ i→ rd N i=rd M i) :
    OuterRun r x p n N :=
  ⟨(hf _ (by decide)).trans h.1,(hf _ (by decide)).trans h.2.1,
   (hf _ (by decide)).trans h.2.2.1,
   h.2.2.2.imp_left (fun hh => hh.move (fun _ _ => hf _ (by lia)))⟩
def arm:Code:=[.branch 5529 z31 z2]
def PW2 (i:Nat):=EW true i
theorem arm_hit (h:Good s.M) (ht:Grid r s.M x p 84192)
    (hy:Packed s.M 5385 (score x p (r.D' i)))
    (hi:rd s.M 5322=toWord i.val) (hh:rd s.M 5302=toWord 84192)
    (hz:rd s.M 5529=0↔score x p (r.D' i)=0)
    (ha:Active r x p) (hn : ∀ j,¬lone x p (r.D' j)) :
    let u:=run I arm s
    Shift s.M u.M (EW true) ∧
      (Match r u.M x p∨(retain true s.M u.M ∧ ∀ j,¬twin r x p i j)):=by
  by_cases hx:rd s.M 5529=0
  · rw [arm,branch_zero hx,skip h]
    exact ⟨stay h _,.inr ⟨⟨rfl,fun _ => rfl⟩,fun _ hh => hh.2.1 (hz.mp hx)⟩⟩
  rw [arm,branch_set hx]
  obtain ⟨hc,hc'⟩:=search_done (I:=I) (duo:=true) (i:=i) h ht hy (fun _ => hi) (fun _ => hh)
  refine ⟨hc,?_⟩
  rcases hc' with ⟨j,⟨hj,hl⟩,h₁,h₂⟩|⟨hj,hb⟩
  · exact .inl ⟨i,j,h₂ rfl,h₁,recover_pair ha hn ⟨hl rfl,mt hz.mpr hx,hj.symm⟩⟩
  exact .inr ⟨hb,fun j ht => hj _ j.isLt ⟨ht.2.2.symm,fun _ => ht.1⟩⟩
theorem arm_step (h:Good s.M) (ht:Grid r s.M x p 84192)
    (ha:Active r x p) (hn : ∀ j,¬lone x p (r.D' j)) (hb:n < 84192)
    (hr:OuterRun r x p n s.M) :
    Shift s.M (step I z32 s).M PairW∧OuterRun r x p (n+1) (step I z32 s).M:=by
  let i:Pos:=⟨n,hb⟩
  obtain ⟨hi,hp,hk,he⟩:=hr
  obtain ⟨h1,hp₁,hz,hy⟩:=load_iter (I:=I) h hp (by unfold keys;exact Bounds.step (by decide))
    (by unfold keys;lia) (le_refl 6)
  have row:=ht i hb
  have huv:=h1.frame.simple (X:=Scratch) (by unfold Scratch LW;intro;lia)
  have hidx:=(h1.frame 5322 (by decide) (by unfold LW;decide)).trans hi
  obtain ⟨h2,hv⟩:=arm_hit (I:=I) (i:=i) h1.ok (ht.next huv)
    (fun j => (hy j.val j.isLt).trans (row j)) hidx
    ((h1.frame 5302 (by decide) (by unfold LW;decide)).trans hk) (hz.trans row.null) ha hn
  have h2' : ∀ i,i=5322∨i=5506∨i=5302∨i=5503 → ¬ EW true i:=by
    simp only [EW,CW,DW,ctr,ite_true,Bool.true_eq_false,false_and,true_and,or_false]
    intro;lia
  obtain ⟨h3,hi₃⟩:=move_idx (I:=I) (d:=5322) h2.ok (.inl rfl)
    ((h2.frame _ (by decide) (h2' _ (by decide))).trans hidx)
  have h12:=h1.merge h2 (Y:=PairW)
    (by simp only [PairW,Scratch,LW,EW,CW,DW,ctr,ite_true,Bool.true_eq_false,false_and,true_and,or_false];intro;omega)
  rw [step_run,head_32,append,append]
  refine ⟨h12.merge h3 (by unfold PairW Scratch;rintro _ (h|rfl);exact h;decide),hi₃,?_,?_,?_⟩
  · rw [show keys+6*(n+1)=keys+6*n+6 by lia]
    exact (h3.frame _ (by decide) (by decide)).trans
      ((h2.frame _ (by decide) (h2' _ (by decide))).trans hp₁)
  · exact (h3.frame _ (by decide) (by decide)).trans
      ((h12.frame _ (by decide) (by unfold PairW;lia)).trans hk)
  rcases hv with hmatch | ⟨hret,hnone⟩
  · exact .inl (hmatch.move fun _ _ => h3.frame _ (by lia) (by lia))
  rcases he with hmatch|he
  · left;apply hmatch.move
    rintro _ (rfl|rfl)
    · exact (h3.frame _ (by decide) (by decide)).trans
        ((hret.2 rfl).trans (h1.frame _ (by decide) (by unfold LW;decide)))
    exact (h3.frame _ (by decide) (by decide)).trans
        (hret.1.trans (h1.frame _ (by decide) (by unfold LW;decide)))
  right;intro j hj
  by_cases hq:j.val=n
  · rw [show j=i from Fin.ext hq];exact hnone
  exact he j (by lia)
def armInit:=[const 5506 keys,const 5322 0,const 5302 84192]
theorem arm_end (h:Good s.M) (ht:EndState r x p s.M)
    (ha:Active r x p) (hn : ∀ j,¬lone x p (r.D' j)) :
    Scan r x p s.M (step I z33 s).M:=by
  have hs:=h.room
  have hh:Shift s.M (run I armInit s).M (fun i => i=5506∨i=5322∨i=5302):=by
    apply shifted h (by decide)
    · intro i hi hx
      simp (disch:=first | decide | exact Ne.symm hx | (intro eq;apply hx;rw [← eq];decide) | omega) only [armInit,run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  have hb:OuterRun r x p 0 (run I armInit s).M:=by
    refine ⟨?_,?_,?_,.inr (fun _ h => (Nat.not_lt_zero _ h).elim)⟩
    all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [armInit,run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_self,rd_set_ne,Nat.mul_zero,Nat.add_zero]
  have hx:=hh.frame.simple (X:=Scratch) (by unfold Scratch;intro;lia)
  obtain ⟨hf,_,_,_,he⟩:=iterate (I:=I) (p:=z32) (W:=PairW) (c:=201) hh.ok
    (by decide) (by decide) (by decide) (by decide) hb.2.2.1 (OuterRun r x p)
    (fun _ _ _ hf h => h.move hf) hb
    (fun _ _ hj hu hr => arm_step hu.ok (ht.grid.next
      (hx.add (hu.frame.simple (fun _ h => h.1)))) ha hn hj hr)
  rw [step_run,show flat z33=armInit ++ [.repeatK 201 5302 84192 z32] from rfl,append,run_repeat]
  refine ⟨⟨hf.ok,hx.add (hf.frame.simple (fun _ h => h.1))⟩,
     (hf.frame _ (by decide) (by unfold PairW;lia)).trans
       ((hh.frame _ (by decide) (by decide)).trans ht.rd0.pivot),?_⟩
  rcases he with he|he
  · exact he
  obtain ⟨i,j,hj⟩:=twins ha hn
  exact (he i i.isLt j hj).elim
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairOuter
section SourceOrdinaryKSRepairSingle
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i:Pos}
def SingleW (i:Nat):=Scratch i∧i ≠5501∧i ≠5502∧i≠5503
def SingleRun (r:Data) (x:Vec) (p:Axis) (n:Nat) (M:Mem) :=
  rd M 5506=toWord (synd+12*n)∧Ready M x p∧Assembler M r x p n
theorem single_step (h:Good s.M) (ht:Table r s.M)
    (hn:n < 75) (hr:SingleRun r x p n s.M) :
    Shift s.M (step I z23 s).M SingleW∧SingleRun r x p (n+1) (step I z23 s).M:=by
  let l:Lanes:=⟨n,hn⟩
  obtain ⟨hp,hh,hw⟩:=hr
  obtain ⟨h1,hx,hz,_⟩:=normalize_spec (I:=I) h hh hp
    (by unfold synd;lia) (by unfold synd;lia) (ht.2 l)
  obtain ⟨h2,ha⟩:=save_next (I:=I) h1.ok l
    (hw.move (fun i hi => h1.frame i (by lia) (by unfold NW;omega))) hz hx
  have h12:=h1.merge h2 (Y:=fun i => NW i∨SaveW i) (fun _ h => h)
  obtain ⟨h3,hp'⟩:=move_ptr (I:=I) h2.ok
    ((h12.frame _ (by decide) (by unfold NW SaveW;decide)).trans hp)
  rw [step_run,head_23,append,append]
  refine ⟨h12.merge h3 (by unfold SingleW Scratch NW SaveW;intro;omega),?_,
    hh.move (fun _ _ => (h3.frame _ (by lia) (by lia)).trans
      (h12.frame _ (by lia) (by unfold NW SaveW;omega))),
    ha.move (fun _ _ => h3.frame _ (by lia) (by lia))⟩
  rw [show synd+12*(n+1)=synd+12*n+12 by lia]
  exact hp'
def singleInit:Code:=[const 5506 synd,const 5302 75,const 5509 0]
def singleLoop:=singleInit ++ [.repeatK 201 5302 75 z23]
theorem single_loop (h:Good s.M) (ht:Table r s.M) (hr:Ready s.M x p) :
    let u:=run I singleLoop s
    Shift s.M u.M SingleW∧SingleRun r x p 75 u.M:=by
  have hs:=h.room
  have hh:Shift s.M (run I singleInit s).M (fun i => i=5506∨i=5302∨i=5509):=by
    apply shifted h (by decide)
    · intro i hi hx
      simp (disch:=first | decide | exact Ne.symm hx | (intro eq;apply hx;rw [← eq];decide) | omega) only [singleInit,run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  have hb:rd (run I singleInit s).M 5302=toWord 75∧SingleRun r x p 0 (run I singleInit s).M:=by
    refine ⟨?_,?_,hr.move (fun _ _ => hh.frame _ (by lia) (by lia)),
      .inl ⟨?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩⟩
    all_goals simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [singleInit,run,const,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,
        Prim.run,rd_set_self,rd_set_ne,Nat.mul_zero,Nat.add_zero,toWord_zero']
  have hx:=hh.frame.simple (X:=SingleW) (by unfold SingleW Scratch;intro;lia)
  obtain ⟨hf,he⟩:=iterate (I:=I) (p:=z23) (W:=SingleW) (c:=201) hh.ok
    (by decide) (by decide) (by decide) (by decide) hb.1 (SingleRun r x p)
    (by
      rintro _ _ _ hf ⟨hb,hr,hh⟩
      exact ⟨(hf _ (by decide)).trans hb,hr.move (fun _ _ => hf _ (by lia)),
        hh.move (fun _ _ => hf _ (by lia))⟩) hb.2
    (fun _ _ hj hu hr => single_step hu.ok
      (ht.next ((hx.add hu.frame).simple (X:=Scratch) (fun _ h => h.1)).wide) hj hr)
  rw [singleLoop,append,run_repeat]
  exact ⟨⟨hf.ok,hx.add hf.frame⟩,he⟩
theorem single_end (h:Good s.M) (ht:Table r s.M) (hf:EndState r x p s.M)
    (ha:Active r x p) (hi:rd s.M 5501=toWord i.val) (hl:lone x p (r.D' i)) :
    Scan r x p s.M (step I z27 s).M:=by
  obtain ⟨h1,_,hr,he⟩:=single_loop (I:=I) h ht hf.rd0
  have h0:=h1.frame.simple (X:=Scratch) (fun _ h => h.1)
  have hidx:=(h1.frame 5501 (by decide) (by unfold SingleW;lia)).trans hi
  rw [step_run,show flat z27=singleLoop ++ [.branch 5509 z26 z2] from rfl,append]
  rcases he with ⟨hz,hn⟩|⟨hz,l,hn,hrow⟩
  · rw [branch_zero hz,skip h1.ok]
    exact ⟨⟨h1.ok,h0⟩,hr.pivot,i,spare,hidx,
      (h1.frame _ (by decide) (by unfold SingleW;lia)).trans hf.spare,
      recover_lone ha hl (fun l => hn l l.isLt)⟩
  rw [branch_set hz]
  obtain ⟨h2,hq⟩:=search_done (I:=I) (duo:=false) (i:=i) h1.ok
    (hf.grid.next h0) hrow (by simp) (by simp)
  have hk : ∀ a,EW false a→Scratch a∧a≠5501∧a≠5503:=by
    simp only [EW,CW,DW,Scratch,ctr,Bool.false_eq_true,ite_false,false_and,true_and,false_or]
    intro; lia
  refine ⟨⟨h2.ok,h0.add (h2.frame.simple (fun i h => (hk i h).1))⟩,
    (h2.frame _ (by decide) (fun h => (hk _ h).2.2 rfl)).trans hr.pivot,?_⟩
  rcases hq with ⟨j,⟨hj,_⟩,hval,_⟩|⟨hj,_⟩
  · exact ⟨i,j,(h2.frame _ (by decide) (fun h => (hk _ h).2.1 rfl)).trans hidx,hval,
      recover_match ha hl hn hj⟩
  obtain ⟨j,hm⟩:=match_found ha hl hn
  exact (hj _ j.isLt ⟨hm,fun h => (Bool.false_ne_true h).elim⟩).elim
def search:=keyCode ++ [.branch 5530 z27 z33]
theorem search_spec (h:Good s.M) (ht:Table r s.M)
    (ha:Active r x p) (hr:Ready s.M x p) :
    let u:=run I search s
    Shift s.M u.M Writes∧Lock r x p u.M:=by
  obtain ⟨h1,hk⟩:=key_scan (I:=I) h ht hr
  rw [search,append]
  rcases hk.tags with ⟨hz,hn⟩ | ⟨hz,i,hidx,hj⟩
  · rw [branch_zero hz]
    obtain ⟨h2,he⟩:=arm_end (I:=I) h1.ok hk ha (fun j => hn _ j.isLt)
    exact ⟨⟨h2.ok,h1.frame.add h2.frame.wide⟩,he⟩
  rw [branch_set hz]
  obtain ⟨h2,he⟩:=single_end (I:=I) h1.ok (ht.next h1.frame) hk ha hidx hj
  exact ⟨⟨h2.ok,h1.frame.add h2.frame.wide⟩,he⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairSingle
section SourceOrdinaryKSRepairAlgebra
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 230000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos}
theorem swap (ha:Active r x p) (hf:Found r x p i j) (hz:r.D' i p=0) :
    Found r x p j i∧r.D' j p≠0:=by
  rcases hf with ⟨a,rfl,_,hn,_⟩|⟨a,b,rfl,rfl,hne,hS⟩
  · rw [r.actual] at hz;contradiction
  rw [r.actual] at hz
  obtain ⟨l,hl⟩:=ha.arises
  have he:=r.inside l
  rw [hS] at he
  refine ⟨.inr ⟨b,a,rfl,rfl,hne.symm,hS.trans (Finset.pair_comm ..)⟩,?_⟩
  rw [r.actual]
  apply Support.pair_first he hne _ hz
  change r.syn l p≠0
  rw [hl]; exact ha.nonzero
structure Selection (r:Data) (x:Vec) (p:Axis) (i j:Pos):Prop where
  chosen:Found r x p i j
  pivot:r.D' i p≠0
def delta (r:Data) (i j:Pos) (p:Axis):=res (r.D' i) p (r.D' j)
def scale (r:Data) (i j:Pos) (p:Axis):=r.D' j p / r.D' i p
def trial (r:Data) (i:Pos) (p:Axis) (l:Lanes):=r.syn l p / r.D' i p
def beta (r:Data) (i j:Pos) (p q:Axis) (l:Lanes) :=
  (r.syn l q - trial r i p l * r.D' i q) / delta r i j p q
def alpha (r:Data) (i j:Pos) (p q:Axis) (l:Lanes) :=
  trial r i p l - beta r i j p q l * scale r i j p
def Root (r:Data) (i j:Pos) (p q:Axis):=delta r i j p q=unit (delta r i j p)
theorem Selection.distinct (h:Selection r x p i j):i≠j:=by
  rcases h.chosen with ⟨a,rfl,rfl,_⟩|⟨a,b,rfl,rfl,hne,_⟩
  · exact ix_ne a
  exact fun he => hne (ix_inj he)
theorem Selection.exact {q:Axis} (h:Selection r x p i j) (hu:Root r i j p q)
    (l:Lanes) (a:Slot) :
    r.e l a=(if ix a=i then alpha r i j p q l else 0) +
      (if ix a=j then beta r i j p q l else 0):=by
  have hp:=h.pivot
  rcases h.chosen with ⟨u,rfl,rfl,hp',he⟩|⟨u,v,rfl,rfl,hne,hS⟩
  · have hz:beta r (ix u) spare p q l=0:=by
      rw [beta,delta,r.default,res0,Pi.zero_apply,div_zero]
    rw [alpha,hz,zero_mul,sub_zero,trial,r.actual,he l]
    simp only [oneCorrection,two,ix_inj.eq_iff,ite_self]
  rw [r.actual] at hp
  have hx:Support.inside {u,v} (r.e l):=hS ▸ r.inside l
  have hn:delta r (ix u) (ix v) p≠0:=by
    intro he
    obtain ⟨k,hk⟩:=Support.denom r.sep hne hp
    rw [delta,r.actual,r.actual] at he
    exact hk (congrFun he k)
  have hh:delta r (ix u) (ix v) p q≠0:=by
    unfold Root at hu
    rw [hu];exact unit_ne hn
  simp only [delta,res,r.actual,Outer.residual] at hh
  have hem:=congrFun (Support.correct_both hp hne hx hh) a
  simp only [ix_inj.eq_iff,alpha,beta,trial,delta,res,Outer.residual,scale,r.actual,Data.syn]
  exact hem
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairAlgebra
section SourceOrdinaryKSRepairSetup
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 320000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos}
def pointers:Code:=[const 5304 ds,op .mul 5510 5501 5212,plus 5510 5510 5304,
    op .mul 5511 5502 5212,plus 5511 5511 5304]
def orient:=pointers ++ readOffset 5504 5510 5503 ++ [.branch 5504 z2 z34]
def labels:=readOffset 5527 5510 5503 ++ readOffset 5528 5511 5503 ++
    invC 5505 5527 ++ mulC 5517 5528 5505
def vectors:=readC 5510 5370 ++ readC 5511 5600 ++ many (batch true) 12
def denominator:=[const 5512 0] ++ choose ++ invC 5514 5529 ++ readOffset 5519 5510 5512
def target:Code:=[op .mul 5520 5501 6116,plus 5520 5520 6100,
  op .mul 5521 5502 6116,plus 5521 5521 6100,const 5506 synd,const 5302 75,const 5522 0]
def correct:=orient ++ labels ++ vectors ++ denominator ++ target ++ [.repeatK 201 5302 75 z37]
structure Pointed (M:Mem) (i j:Pos) (p:Axis):Prop where
  ip:rd M 5501=toWord i.val
  jp:rd M 5502=toWord j.val
  axis:rd M 5503=toWord p.val
  iu:rd M 5510=toWord (ds+12*i.val)
  ju:rd M 5511=toWord (ds+12*j.val)
theorem Pointed.move (h:Pointed M i j p)
    (hf : ∀ i,i=5501∨i=5502∨i=5503∨i=5510∨i=5511→ rd N i=rd M i) :
    Pointed N i j p:=⟨(hf _ (by decide)).trans h.ip,(hf _ (by decide)).trans h.jp,
      (hf _ (by decide)).trans h.axis,(hf _ (by decide)).trans h.iu,(hf _ (by decide)).trans h.ju⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairSetup
section SourceOrdinaryKSRepairCoef
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis}
def site (k:Nat):=k=5501∨k=5502∨k=5503∨k=5510∨k=5511
structure Scaled (M:Mem) (r:Data) (i j:Pos) (p:Axis)  : Prop extends Pointed M i j p where
  inv:Read (rd M 5505) (r.D' i p)⁻¹
  coeff:Read (rd M 5517) (scale r i j p)
theorem labels_spec (h:Good s.M) (ht:Table r s.M) (hp:Pointed s.M i j p) :
    let u:=run I labels s
    Shift s.M u.M Scratch∧Scaled u.M r i j p:=by
  obtain ⟨h1,hx⟩:=read_offset (I:=I) (d:=5527) h (by unfold free;decide)
    hp.iu hp.axis (by unfold ds;lia) (by unfold ds;lia)
  obtain ⟨h2,hy⟩:=read_offset (I:=I) (d:=5528) h1.ok (by unfold free;decide)
    ((h1.frame _ (by decide) (by decide)).trans hp.ju)
    ((h1.frame _ (by decide) (by decide)).trans hp.axis)
    (by unfold ds;lia) (by unfold ds;lia)
  obtain ⟨h3,he⟩:=inv_spec (I:=I) (d:=5505) (a:=5527) h2.ok
    (by unfold free;decide) (by unfold free;decide) (by decide)
  obtain ⟨h4,hm⟩:=mul_spec (I:=I) (d:=5517) (a:=5528) (b:=5505) h3.ok (by unfold free;decide)
  have hf:=(h1.merge h2 (Y:=fun i => i=5532∨i=5527∨i=5528) (by intro;lia)).merge
    (h3.merge h4 (Y:=fun i => IW 5505 i∨i=5517∨i=6066) (fun _ h => h))
    (Y:=fun k => Scratch k ∧ ¬site k) (by intro k; unfold Scratch IW site;omega)
  have hx':=(ht.1 i p).inv
  have h1':=h1.frame (ds+12*j.val+p.val) (by unfold ds;exact Bounds.offset (by decide)) (by unfold ds;lia)
  rw [h2.frame 5527 (by decide) (by decide),hx] at he
  rw [← he] at hx'
  rw [labels,append,append,append]
  refine ⟨⟨h4.ok,hf.frame.simple (fun _ h => h.1)⟩,
    ⟨hp.move (fun _ hs => hf.frame _ (by lia) (fun h => h.2 hs)),?_,?_⟩⟩
  · rw [h4.frame 5505 (by decide) (by decide)];exact hx'
  rw [hm,h3.frame 5528 (by decide) (by unfold IW;decide),hy,h1',scale,div_eq_mul_inv]
  exact (ht.1 j p).mul hx'
theorem Scaled.move (h:Scaled M r i j p)
    (hf : ∀ i,site i∨i=5505∨i=5517→ rd N i=rd M i):Scaled N r i j p:=by
  refine ⟨h.toPointed.move (fun _ hi => hf _ (.inl hi)),?_,?_⟩
  · rw [hf _ (.inr (.inl rfl))];exact h.inv
  rw [hf _ (.inr (.inr rfl))];exact h.coeff
theorem vectors_spec (h:Good s.M) (ht:Table r s.M) (hp:Scaled s.M r i j p) :
    let u:=run I vectors s
    Shift s.M u.M Scratch∧Scaled u.M r i j p∧Row u.M 5600 (delta r i j p):=by
  obtain ⟨h1,hx⟩:=read_spec (I:=I) (d:=5370) h (.inl rfl)
    (by unfold ds;exact Bounds.step (by decide)) (by unfold ds;lia) hp.iu (ht.1 i)
  obtain ⟨h2,hy⟩:=read_spec (I:=I) (d:=5600) h1.ok (.inr rfl)
    (by unfold ds;exact Bounds.step (by decide)) (by unfold ds;lia)
    ((h1.frame _ (by decide) (by decide)).trans hp.ju)
    ((ht.next (h1.frame.simple (X:=Scratch) (by unfold Scratch;intro;lia)).wide).1 j)
  have h12:=h1.merge h2 (Y:=fun i => i=5532∨(5370≤ i∧i < 5382) ∨
      (5600≤ i∧i < 5612)) (by intro;lia)
  have hc:=hp.coeff
  rw [← h12.frame 5517 (by decide) (by decide)] at hc
  obtain ⟨h3,hv⟩:=residual_spec (I:=I) (p:=p) h2.ok hy
    (hx.move (fun _ _ _ => h2.frame _ (by lia) (by lia))) hc
  have hf:=h12.merge h3 (Y:=fun k => Scratch k ∧ ¬(site k∨k=5505∨k=5517))
    (by unfold Scratch VW zone site; intro;omega)
  rw [vectors,append,append]
  exact ⟨⟨h3.ok,hf.frame.simple (fun _ h => h.1)⟩,
    hp.move (fun _ hi => hf.frame _ (by unfold site at hi;lia) (fun h => h.2 hi)),hv⟩
structure Params (M:Mem) (r:Data) (i j:Pos) (p q:Axis):Prop where
  left:rd M 5503=toWord p.val
  right:rd M 5512=toWord q.val
  inv:Read (rd M 5505) (r.D' i p)⁻¹
  coeff:Read (rd M 5517) (scale r i j p)
  den:Read (rd M 5514) (delta r i j p q)⁻¹
  gamma:Read (rd M 5519) (r.D' i q)
def slots (k:Nat):=k=5503∨k=5512∨k=5505∨k=5517∨k=5514∨k=5519
theorem Params.move (h:Params M r i j p q)
    (hf : ∀ i,slots i→ rd N i=rd M i):Params N r i j p q:=by
  have ht : ∀ i,slots i→ rd N i=rd M i:=hf
  refine ⟨(hf _ (by unfold slots;decide)).trans h.left,(hf _ (by unfold slots;decide)).trans h.right,
    ?_,?_,?_,?_⟩
  all_goals rw [hf _ (by unfold slots;decide)]; first | exact h.inv | exact h.coeff | exact h.den | exact h.gamma
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairCoef
section SourceOrdinaryKSRepairCalc
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def form:=readOffset 5525 5506 5503 ++ readOffset 5526 5506 5512 ++
  mulC 5539 5525 5505 ++ mulC 5537 5539 5519 ++ [op .xor 5537 5537 5526] ++
  mulC 5518 5537 5514 ++ mulC 5538 5518 5517 ++ [op .xor 5539 5539 5538]
def CWrites (a:Nat):=a=5532∨a=5525∨a=5526∨a=5539∨a=5537∨a=5518 ∨
  a=5538∨a=6066
theorem calc_spec (h:Good s.M) (hr:Params s.M r i j p q)
    (hu:rd s.M 5506=toWord (synd+12*l.val)) (hx:Row s.M (synd+12*l.val) (r.syn l)) :
    let u:=run I form s
    Shift s.M u.M CWrites∧Read (rd u.M 5539) (alpha r i j p q l) ∧
      Read (rd u.M 5518) (beta r i j p q l):=by
  obtain ⟨h1,he1⟩:=read_offset (I:=I) (d:=5525) h (by unfold free;decide) hu hr.left
    (by unfold synd;lia) (by unfold synd;lia)
  obtain ⟨h2,he2⟩:=read_offset (I:=I) (d:=5526) h1.ok (by unfold free;decide)
    ((h1.frame 5506 (by decide) (by decide)).trans hu)
    ((h1.frame 5512 (by decide) (by decide)).trans hr.right)
    (by unfold synd;lia) (by unfold synd;lia)
  have h12:=h1.merge h2 (Y:=fun k => k=5532∨k=5525∨k=5526) (by intro;lia)
  obtain ⟨h3,he3⟩:=mul_spec (I:=I) (d:=5539) (a:=5525) (b:=5505) h2.ok (by unfold free;decide)
  rw [h2.frame 5525 (by decide) (by decide),he1,h12.frame 5505 (by decide) (by decide)] at he3
  have ha:=(hx p).mul hr.inv
  rw [← he3,← div_eq_mul_inv] at ha
  obtain ⟨h4,he4⟩:=mul_spec (I:=I) (d:=5537) (a:=5539) (b:=5519) h3.ok (by unfold free;decide)
  have h34:=h3.merge h4 (Y:=fun k => k=5539∨k=6066∨k=5537) (by intro;lia)
  have h123:=h12.merge h3 (Y:=CWrites) (by unfold CWrites;intro;lia)
  rw [h123.frame 5519 (by decide) (by unfold CWrites;decide)] at he4
  obtain ⟨h5,he5⟩:=xor_spec (I:=I) (d:=5537) (a:=5537) (b:=5526) h4.ok (by unfold free;decide)
  rw [he4,h34.frame 5526 (by decide) (by decide),he2,
    h1.frame (synd+12*l.val+q.val) (by unfold synd;exact Bounds.offset (by decide)) (by unfold synd;lia),
    BitVec.xor_comm] at he5
  have ha':=(hx q).sub (ha.mul hr.gamma)
  rw [← he5] at ha'
  have h45:=h4.merge h5 (Y:=fun k => k=5537∨k=6066) (by rintro _ (h|rfl);exact h;decide)
  have h15:=h123.merge h45 (Y:=CWrites) (by unfold CWrites;rintro _ (h|rfl|rfl);exact h;all_goals decide)
  obtain ⟨h6,he6⟩:=mul_spec (I:=I) (d:=5518) (a:=5537) (b:=5514) h5.ok (by unfold free;decide)
  rw [h15.frame 5514 (by decide) (by unfold CWrites;decide)] at he6
  have hb:=ha'.mul hr.den
  rw [← he6,← div_eq_mul_inv] at hb
  have h16:=h15.merge h6 (Y:=CWrites) (by unfold CWrites;rintro _ (h|rfl|rfl);exact h;all_goals decide)
  obtain ⟨h7,he7⟩:=mul_spec (I:=I) (d:=5538) (a:=5518) (b:=5517) h6.ok (by unfold free;decide)
  rw [h16.frame 5517 (by decide) (by unfold CWrites;decide)] at he7
  obtain ⟨h8,he8⟩:=xor_spec (I:=I) (d:=5539) (a:=5539) (b:=5538) h7.ok (by unfold free;decide)
  have h67:=h6.merge h7 (Y:=fun k => k=5518∨k=5538∨k=6066) (by intro;lia)
  have h78:=h7.merge h8 (Y:=fun k => k=5539∨k=5538∨k=6066) (by intro;lia)
  rw [form,append,append,append,append,append,append,append]
  refine ⟨h16.merge h78 (by unfold CWrites;intro;(rintro (h|rfl|rfl|rfl);exact h;all_goals decide)),?_,?_⟩
  · rw [he8,he7,h67.frame 5539 (by decide) (by decide),h45.frame 5539 (by decide) (by decide)]
    exact ha.sub (hb.mul hr.coeff)
  rw [h78.frame 5518 (by decide) (by decide)]
  exact hb
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairCalc
section SourceOrdinaryKSRepairLane
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def writeLane (d a:Nat):Code :=
   [op .shl 6052 d 5522,.load 5504 a,op .xor 5504 5504 6052] ++ [.store a 5504]
def WW (addr i:Nat):=i=5504∨i=6052∨i=addr
theorem up_spec (h:Good s.M) (ha:a=5520∨a=5521) (hu:rd s.M a=toWord addr)
    (hl:65536≤addr) (hh:addr < 2^34) :
    let u:=run I [op .shl 6052 d 5522,.load 5504 a,op .xor 5504 5504 6052] s
    Shift s.M u.M (fun k => k=5504∨k=6052) ∧
      rd u.M 5504=rd s.M addr ^^^ (rd s.M d <<< ((rd s.M 5522).toNat % 64)):=by
  have hs:=h.room
  constructor
  · apply shifted h (by rcases ha with rfl|rfl <;> simp +decide [op,Op.check,Prim.dst])
    · intro i hi hne
      simp (disch:=first | decide | exact Ne.symm hne | (intro eq;apply hne;rw [← eq];decide) | omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg; intro;omega
  simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
    [run,op,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,
      rd_set_ne,rd_set_self,hu,toNat_toWord,XOp.eval]
theorem once_spec (h:Good s.M) (ha:a=5520∨a=5521) (hu:rd s.M a=toWord addr)
    (hl:65536≤addr) (hh:addr < 2^34) :
    let u:=run I [.store a 5504] s
    Shift s.M u.M (fun k => k=addr)∧rd u.M addr=rd s.M 5504:=by
  have hs:=h.room
  have hz (i:Nat) (hi:256≤ i):=rd_storeM h.inv (v:=5504) (i:=i)
    hu (by unfold regs;exact Nat.le_trans (by decide) hl) (Nat.lt_trans hh (by decide)) (Nat.lt_of_lt_of_le hh hs) (by unfold cTmp;rintro rfl;revert ha;decide) (by decide)
      (by unfold cTmp;exact Bounds.above hi)
  constructor
  · apply shifted h (by rcases ha with rfl|rfl <;> decide)
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,hz,ite_false,show i≠addr by omega]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,hz,ite_true]
theorem write_lane_spec (h:Good s.M) (ha:a=5520∨a=5521) (hu:rd s.M a=toWord addr)
    (hl:65536≤addr) (hh:addr < 2^34) :
    let u:=run I (writeLane d a) s
    Shift s.M u.M (WW addr)∧rd u.M addr=rd s.M addr ^^^ (rd s.M d <<< ((rd s.M 5522).toNat % 64)):=by
  let v:=run I [op .shl 6052 d 5522,.load 5504 a,op .xor 5504 5504 6052] s
  obtain ⟨h1,he⟩:=up_spec (I:=I) (d:=d) h ha hu hl hh
  have hp:rd v.M a=toWord addr:=(h1.frame a (by lia) (by lia)).trans hu
  obtain ⟨h2,hz⟩:=once_spec (I:=I) h1.ok ha hp hl hh
  rw [writeLane,append]
  exact ⟨h1.merge h2 (by unfold WW;intro;lia),hz.trans he⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairLane
section SourceOrdinaryKSRepairView
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def cell (j:Pos) (n:Nat):=rhsBase + 48*j.val + n/2
def sh (n:Nat):=32*(n%2)
def view (M:Mem) (j:Pos) (l:Nat) :=
  eval32 (lane M (rhsBase+48*j.val) l)
theorem prt (x:Word) (h:x.toNat < 2^32) (n m:Nat) :
    (((x <<< sh n) >>> sh m) &&& 0xffffffff)=if n%2=m%2 then x else 0:=by
  have ha:n%2=0∨n%2=1:=by lia
  have hb:m%2=0∨m%2=1:=by lia
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (0xffffffff:Word).toNat=2^32-1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,sh,sh]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    simp only [ha,hb,ite_true,ite_false,show (0:Nat)≠1 by decide,show (1:Nat)≠0 by decide,
      show (0:Word).toNat=0 by rfl] <;> lia
theorem low_xor (x y:Word) (m:Nat) :
    (((x ^^^ y) >>> m) &&& 0xffffffff) =
    ((x >>> m) &&& 0xffffffff) ^^^ ((y >>> m) &&& 0xffffffff):=by
  apply BitVec.eq_of_toNat_eq
  rw [shr_xor,BitVec.toNat_and,BitVec.toNat_xor,BitVec.toNat_xor,
      BitVec.toNat_and,BitVec.toNat_and,Nat.and_xor_distrib_right]
def outArea (a:Nat) := ∃ j:Pos,rhsBase + 48*j.val≤a∧a < rhsBase + 48*j.val + 38
def affects (a:Nat):=Scratch a∨outArea a
def Patch (M N:Mem) (j:Pos) (l:Lanes) (b:H) := ∀ u:Pos,∀ c:Nat,c < 96 →
  view N u c=view M u c + if u=j∧c=l.val then embed b else 0
theorem change_view {b:H} {z:Word} (hv:Read z b)
    (hf:Keep M N (WW (cell j l.val)))
    (he:rd N (cell j l.val)=rd M (cell j l.val) ^^^ (z <<< sh l.val)) :
    Patch M N j l b:=by
  intro u c hc
  change eval32 ((rd N (cell u c) >>> sh c) &&& _) =
    eval32 ((rd M (cell u c) >>> sh c) &&& _) + _
  by_cases ha:cell u c=cell j l.val
  · have ht:(l.val%2=c%2)↔(u=j∧c=l.val):=by
      simp only [cell,Fin.ext_iff] at ha ⊢
      lia
    rw [ha,he,low_xor,prt z hv.1,eval32_xor]
    simp only [ht,apply_ite eval32,hv.2,eval32_zero]
  have hh : ¬(u=j∧c=l.val):=by rintro ⟨rfl,rfl⟩;exact ha rfl
  rw [hf _ (by unfold cell rhsBase;exact Bounds.offset (by decide)) (by unfold WW; unfold cell rhsBase at ha ⊢;lia),ite_eq_right hh,add_zero]
theorem patch_spec {b:H} (h:Good s.M) (ha:a=5520∨a=5521)
    (hu:rd s.M a=toWord (cell j l.val))
    (hw:rd s.M 5522=toWord (sh l.val)) (hv:Read (rd s.M d) b) :
    let u:=run I (writeLane d a) s
    Shift s.M u.M (WW (cell j l.val))∧Patch s.M u.M j l b:=by
  obtain ⟨h1,he⟩:=write_lane_spec (I:=I) (d:=d) h ha hu
    (by unfold cell rhsBase;exact Bounds.offset (by decide)) (by unfold cell rhsBase;lia)
  rw [hw,toNat_toWord (by unfold sh;lia),Nat.mod_eq_of_lt (by unfold sh;lia)] at he
  exact ⟨h1,change_view hv h1.frame he⟩
theorem view_eq (hf:Keep M N Scratch) (u:Pos) (c:Nat):view N u c=view M u c:=by
  unfold view lane
  rw [hf _ (by unfold rhsBase;exact Bounds.offset (by decide)) (by unfold Scratch rhsBase;lia)]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairView
section SourceOrdinaryKSRepairPrim
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
theorem mulptr (a b d:Nat) :
   toWord a * toWord b + toWord d=toWord (d+b*a):=by
  rw [toWord_mul',toWord_add,Nat.mul_comm a b,Nat.add_comm]
def tmp (d:Nat):=5300≤d∧d < 6100
theorem prim_spec (o:XOp) (h:Good s.M) (hd:tmp d) :
    let u:=run I [op o d a b] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=o.eval (rd s.M a) (rd s.M b):=by
  have hs:=h.room
  unfold tmp at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp [op,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | omega) only [run,op,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
theorem set_spec (h:Good s.M) (hd:tmp d) :
    let u:=run I [const d n] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord n:=by
  have hs:=h.room
  unfold tmp at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp [const,Op.check,Prim.dst,hd']
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | omega) only [run,const,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,runPrims_cons,runPrims_nil,Prim.run,rd_set_self]
def strides (dst src y z:Nat):=[op .mul dst src y] ++ [plus dst dst z]
theorem stride_spec {src dst y z f g:Nat} (h:Good s.M) (hd:tmp dst)
    (hm:rd s.M src=toWord n) (hy:rd s.M y=toWord f) (hz:rd s.M z=toWord g)
    (hl:256≤z) (hne:z≠dst) :
    let u:=run I (strides dst src y z) s
    Shift s.M u.M (fun i => i=dst)∧rd u.M dst=toWord (g+f*n):=by
  obtain ⟨h1,he⟩:=prim_spec (a:=src) (b:=y) (I:=I) .mul h hd
  obtain ⟨h2,hp⟩:=prim_spec (a:=dst) (b:=z) (I:=I) .add h1.ok hd
  rw [strides,append]
  refine ⟨h1.merge h2 (fun _ h => h.elim id id),?_⟩
  rw [plus,hp,he,h1.frame z hl hne,hm,hy,hz]
  exact mulptr n f g
theorem ptr_spec (h:Good s.M) (hi:rd s.M 5501=toWord i.val)
    (hj:rd s.M 5502=toWord j.val) (hp:rd s.M 5503=toWord p.val) :
    let u:=run I pointers s
    Shift s.M u.M Scratch∧Pointed u.M i j p:=by
  obtain ⟨h1,he⟩:=set_spec (I:=I) (d:=5304) (n:=ds) h (by unfold tmp;decide)
  obtain ⟨h2,hl⟩:=stride_spec (I:=I) (dst:=5510) (f:=12) (y:=5212) h1.ok (by unfold tmp;decide)
    ((h1.frame 5501 (by decide) (by decide)).trans hi) h1.ok.width he (by decide) (by decide)
  have h12:=h1.merge h2 (Y:=fun k => k=5304∨k=5510) (fun _ h => h)
  obtain ⟨h3,hr⟩:=stride_spec (I:=I) (dst:=5511) (f:=12) (y:=5212) h2.ok (by unfold tmp;decide)
    ((h12.frame 5502 (by decide) (by decide)).trans hj) h2.ok.width
    ((h2.frame 5304 (by decide) (by decide)).trans he) (by decide) (by decide)
  have hf:=h12.merge h3 (Y:=fun k => k=5304∨k=5510∨k=5511) (by intro;lia)
  rw [show pointers=[const 5304 ds] ++ strides 5510 5501 5212 5304 ++
     strides 5511 5502 5212 5304 from rfl,append,append]
  exact ⟨⟨hf.ok,hf.frame.simple (by unfold Scratch;intro;lia)⟩,
    (hf.frame _ (by decide) (by decide)).trans hi,(hf.frame _ (by decide) (by decide)).trans hj,
    (hf.frame _ (by decide) (by decide)).trans hp,(h3.frame _ (by decide) (by decide)).trans hl,hr⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairPrim
section SourceOrdinaryKSRepairRoot
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
theorem find_root (h:Good s.M) (hv:Row s.M 5600 (delta r i j p)) :
    let u:=run I ([const 5512 0] ++ choose) s
    Shift s.M u.M PW ∧ ∃ q:Axis,Root r i j p q∧rd u.M 5512=toWord q.val ∧
      Read (rd u.M 5529) (delta r i j p q):=by
  obtain ⟨h1,hz⟩:=cst (I:=I) (d:=5512) (n:=0) h (by decide)
  obtain ⟨h2,hr,h0,hq⟩:=choose_spec (I:=I) h1.ok
    (hv.move (fun _ _ _ => h1.frame _ (by lia) (by lia)))
  rw [append]
  refine ⟨h1.merge h2 (by unfold PW;intro;lia),?_⟩
  by_cases hh:delta r i j p=0
  · refine ⟨0,?_,(h0 hh).trans hz,?_⟩
    · rw [Root,hh,Pi.zero_apply,((unit_iff _).mpr rfl)]
    rw [hh,Pi.zero_apply]
    rwa [(unit_iff _).mpr hh] at hr
  obtain ⟨q,hq,he⟩:=hq hh
  exact ⟨q,he.symm,hq,by rw [← he];exact hr⟩
theorem denominator_spec (h:Good s.M) (ht:Table r s.M) (hp:Scaled s.M r i j p)
    (hv:Row s.M 5600 (delta r i j p)) :
    let u:=run I denominator s
    Shift s.M u.M Scratch ∧ ∃ q,Root r i j p q∧Params u.M r i j p q ∧
      rd u.M 5501=toWord i.val∧rd u.M 5502=toWord j.val:=by
  obtain ⟨h1,q,hr,hq,hu⟩:=find_root (I:=I) h hv
  obtain ⟨h2,he⟩:=inv_spec (I:=I) (d:=5514) (a:=5529) h1.ok
    (by unfold free;decide) (by unfold free;decide) (by decide)
  have h12:=h1.merge h2 (Y:=fun k => PW k∨IW 5514 k) (fun _ a => a)
  have hq':=(h2.frame 5512 (by decide) (by unfold IW;decide)).trans hq
  obtain ⟨h3,hg⟩:=read_offset (I:=I) (d:=5519) h2.ok (by unfold free;decide)
    ((h12.frame 5510 (by decide) (by unfold PW IW;decide)).trans hp.iu) hq'
    (by unfold ds;lia) (by unfold ds;lia)
  have hf:=h12.merge h3 (Y:=fun k => PW k∨IW 5514 k∨k=5532∨k=5519) (by tauto)
  have hs:=hp.move (N:=_) (fun _ hi => hf.frame _ (by unfold site at hi;lia)
    (by unfold PW IW; unfold site at hi;omega))
  rw [denominator,append,append]
  refine ⟨⟨hf.ok,hf.frame.simple (by unfold Scratch PW IW;intro;lia)⟩,
    q,hr,⟨hs.axis,(h3.frame _ (by decide) (by decide)).trans hq',hs.inv,hs.coeff,?_,?_⟩,hs.ip,hs.jp⟩
  · rw [h3.frame 5514 (by decide) (by decide),he]
    exact hu.inv
  rw [hg]
  exact (ht.next (h12.frame.simple (X:=Scratch) (by unfold Scratch PW IW;intro;lia)).wide).1 i q
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairRoot
section SourceOrdinaryKSRepairSwap
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def exchange (a b:Nat):=[cp 6052 a] ++ [cp a b] ++ [cp b 6052]
theorem move_spec (h:Good s.M) (hd:tmp d) :
    let u:=run I [cp d a] s
    Shift s.M u.M (fun k => k=d)∧rd u.M d=rd s.M a:=by
  obtain ⟨hh,he⟩:=prim_spec (I:=I) (a:=a) (b:=3015) .xor h hd
  rw [cp]
  refine ⟨hh,?_⟩
  rw [he,h.zero]
  exact BitVec.xor_zero
theorem exchange_spec (h:Good s.M) (ha:tmp a) (hb:tmp b) (hu:a≠6052) (hv:b≠6052)
    (hne:a≠b) :
    let u:=run I (exchange a b) s
    Shift s.M u.M (fun k => k=6052∨k=a∨k=b)∧rd u.M a=rd s.M b∧rd u.M b=rd s.M a:=by
  obtain ⟨h1,he1⟩:=move_spec (I:=I) (d:=6052) (a:=a) h (by unfold tmp;decide)
  obtain ⟨h2,he2⟩:=move_spec (I:=I) (a:=b) h1.ok ha
  obtain ⟨h3,he3⟩:=move_spec (I:=I) (a:=6052) h2.ok hb
  unfold tmp at ha hb
  rw [exchange,append,append]
  refine ⟨h1.merge (h2.merge h3 (Y:=fun k => k=a∨k=b) (fun _ a => a)) (fun _ h => h),?_,?_⟩
  · rw [h3.frame a (Nat.le_trans (by decide) ha.1) hne,he2,h1.frame b (Nat.le_trans (by decide) hb.1) hv]
  rw [he3,h2.frame 6052 (by decide) hu.symm,he1]
theorem swapped (h:Good s.M) (hp:Pointed s.M i j p) :
    let u:=step I z34 s
    Shift s.M u.M Scratch∧Pointed u.M j i p:=by
  obtain ⟨h1,ha,hb⟩:=exchange_spec (I:=I) (a:=5501) (b:=5502) h (by unfold tmp;decide)
    (by unfold tmp;decide) (by decide) (by decide) (by decide)
  obtain ⟨h2,hc,hd⟩:=exchange_spec (I:=I) (a:=5510) (b:=5511) h1.ok (by unfold tmp;decide)
    (by unfold tmp;decide) (by decide) (by decide) (by decide)
  rw [step_run,show flat z34=exchange 5501 5502 ++ exchange 5510 5511 from rfl,append]
  refine ⟨h1.merge h2 (by unfold Scratch;intro;lia),?_,?_,?_,?_,?_⟩
  · rw [h2.frame 5501 (by decide) (by decide),ha,hp.jp]
  · rw [h2.frame 5502 (by decide) (by decide),hb,hp.ip]
  · rw [h2.frame 5503 (by decide) (by decide),h1.frame 5503 (by decide) (by decide),hp.axis]
  · rw [hc,h1.frame 5511 (by decide) (by decide),hp.ju]
  rw [hd,h1.frame 5510 (by decide) (by decide),hp.iu]
theorem orient_spec (h:Good s.M) (ht:Table r s.M) (ha:Active r x p) (hl:Lock r x p s.M) :
    let u:=run I orient s
    Shift s.M u.M Scratch ∧ ∃ i j,Selection r x p i j∧Pointed u.M i j p:=by
  obtain ⟨hp,i,j,hi,hj,hf⟩:=hl
  obtain ⟨h1,hp'⟩:=ptr_spec (I:=I) h hi hj hp
  obtain ⟨h2,hv⟩:=read_offset (I:=I) (d:=5504) h1.ok (by unfold free;decide)
    hp'.iu hp'.axis (by unfold ds;lia) (by unfold ds;lia)
  have hz:=(ht.next h1.frame.wide).1 i p
  rw [← hv] at hz
  have h3:=hp'.move (N:=_) (fun _ _ => h2.frame _ (by lia) (by lia))
  have hs:=h1.frame.add (h2.frame.simple (by unfold Scratch; intro;lia))
  rw [orient,append,append]
  by_cases hh:r.D' i p=0
  · rw [branch_zero (hz.zero.mpr hh)]
    obtain ⟨h4,hp''⟩:=swapped (I:=I) h2.ok h3
    exact ⟨⟨h4.ok,hs.add h4.frame⟩,j,i,⟨(swap ha hf hh).1,(swap ha hf hh).2⟩,hp''⟩
  rw [branch_set (mt hz.zero.mp hh),skip h2.ok]
  exact ⟨⟨h2.ok,hs⟩,i,j,⟨hf,hh⟩,h3⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairSwap
section SourceOrdinaryKSRepairBump
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def bump:=[op .shr 6052 5522 5205] ++ [plus 5520 5520 6052] ++ [plus 5521 5521 6052] ++
    [op .xor 5522 5522 3016] ++ [plus 5506 5506 5212]
structure Taps (M:Mem) (i j:Pos) (n:Nat):Prop where
  left:rd M 5520=toWord (cell i n)
  right:rd M 5521=toWord (cell j n)
  high:rd M 5522=toWord (sh n)
  lane:rd M 5506=toWord (synd+12*n)
def ptr (k:Nat):=k=5520∨k=5521∨k=5522∨k=5506
def Needed (k:Nat):=ptr k∨slots k
theorem Taps.move (h:Taps M i j n) (hf : ∀ i,ptr i→ rd N i=rd M i):Taps N i j n :=
  ⟨(hf _ (by unfold ptr;decide)).trans h.left,(hf _ (by unfold ptr;decide)).trans h.right,
   (hf _ (by unfold ptr;decide)).trans h.high,(hf _ (by unfold ptr;decide)).trans h.lane⟩
theorem shspec (n:Nat) :
    XOp.shr.eval (toWord (sh n)) 5=toWord (n%2) ∧
    XOp.xor.eval (toWord (sh n)) 32=toWord (sh (n+1)):=by
  unfold sh
  rcases (show n%2=0∨n%2=1 by lia) with h|h
  · rw [h,show (n+1)%2=1 by lia];decide
  rw [h,show (n+1)%2=0 by lia];decide
def BW (k:Nat):=ptr k∨k=6052
theorem bump_one (j:Pos) (n:Nat) :
    XOp.add.eval (toWord (cell j n)) (toWord (n%2))=toWord (cell j (n+1)):=by
  refine (toWord_add _ _).trans ?_
  congr 1
  unfold cell;lia
theorem bump_spec (h:Good s.M) (ht:Taps s.M i j n) :
    let u:=run I bump s
    Shift s.M u.M BW∧Taps u.M i j (n+1):=by
  obtain ⟨h1,he1⟩:=prim_spec (I:=I) (d:=6052) (a:=5522) (b:=5205) .shr h (by unfold tmp;decide)
  rw [ht.high,h.five,(shspec n).1] at he1
  obtain ⟨h2,he2⟩:=prim_spec (I:=I) (d:=5520) (a:=5520) (b:=6052) .add h1.ok (by unfold tmp;decide)
  rw [h1.frame 5520 (by decide) (by decide),ht.left,he1,bump_one] at he2
  obtain ⟨h3,he3⟩:=prim_spec (I:=I) (d:=5521) (a:=5521) (b:=6052) .add h2.ok (by unfold tmp;decide)
  have h12:=h1.merge h2 (Y:=fun k => k=6052∨k=5520) (fun _ h => h)
  rw [h12.frame 5521 (by decide) (by decide),ht.right,
      h2.frame 6052 (by decide) (by decide),he1,bump_one] at he3
  have h123:=h12.merge h3 (Y:=fun k => k=6052∨k=5520∨k=5521) (by intro;lia)
  obtain ⟨h4,he4⟩:=prim_spec (I:=I) (d:=5522) (a:=5522) (b:=3016) .xor h3.ok (by unfold tmp;decide)
  rw [h123.frame 5522 (by decide) (by decide),ht.high,h3.ok.half,(shspec n).2] at he4
  obtain ⟨h5,he5⟩:=prim_spec (I:=I) (d:=5506) (a:=5506) (b:=5212) .add h4.ok (by unfold tmp;decide)
  rw [h4.frame 5506 (by decide) (by decide),h123.frame 5506 (by decide) (by decide),ht.lane,h4.ok.width] at he5
  have h45:=h4.merge h5 (Y:=fun k => k=5522∨k=5506) (fun _ h => h)
  rw [bump,append,append,append,append,plus,plus,plus]
  refine ⟨h123.merge h45 (by unfold BW ptr; intro;lia),?_,?_,?_,?_⟩
  · rw [h45.frame 5520 (by decide) (by decide),h3.frame 5520 (by decide) (by decide),he2]
  · rw [h45.frame 5521 (by decide) (by decide),he3]
  · rw [h5.frame 5522 (by decide) (by decide),he4]
  rw [he5,show synd+12*(n+1)=synd+12*n+12 by lia]
  exact toWord_add _ 12
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairBump
section SourceOrdinaryKSRepairTarget
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def TW (k:Nat):=ptr k∨k=5302
theorem target_spec (h:Good s.M) (hi:rd s.M 5501=toWord i.val)
    (hj:rd s.M 5502=toWord j.val) :
    let u:=run I target s
    Shift s.M u.M TW∧Taps u.M i j 0∧rd u.M 5302=toWord 75:=by
  obtain ⟨h1,ha⟩:=stride_spec (I:=I) (dst:=5520) (f:=48) (y:=6116) h (by unfold tmp;decide)
    hi h.stride h.rhs (by decide) (by decide)
  obtain ⟨h2,hb⟩:=stride_spec (I:=I) (dst:=5521) (f:=48) (y:=6116) h1.ok (by unfold tmp;decide)
    ((h1.frame _ (by decide) (by decide)).trans hj) h1.ok.stride h1.ok.rhs (by decide) (by decide)
  obtain ⟨h3,he⟩:=set_spec (I:=I) (d:=5506) (n:=synd) h2.ok (by unfold tmp;decide)
  obtain ⟨h4,hf⟩:=set_spec (I:=I) (d:=5302) (n:=75) h3.ok (by unfold tmp;decide)
  obtain ⟨h5,hg⟩:=set_spec (I:=I) (d:=5522) (n:=0) h4.ok (by unfold tmp;decide)
  have h12:=h1.merge h2 (Y:=fun k => k=5520∨k=5521) (fun _ h => h)
  have h45:=h4.merge h5 (Y:=fun k => k=5302∨k=5522) (fun _ h => h)
  have h345:=h3.merge h45 (Y:=fun k => k=5506∨k=5302∨k=5522) (fun _ h => h)
  rw [show target=strides 5520 5501 6116 6100 ++ strides 5521 5502 6116 6100 ++
    [const 5506 synd] ++ [const 5302 75] ++ [const 5522 0] from rfl,append,append,append,append]
  exact ⟨h12.merge h345 (by unfold TW ptr;intro;lia),
    ⟨(h345.frame _ (by decide) (by decide)).trans ((h2.frame _ (by decide) (by decide)).trans ha),
    (h345.frame _ (by decide) (by decide)).trans hb,hg,
    (h45.frame _ (by decide) (by decide)).trans he⟩,(h5.frame _ (by decide) (by decide)).trans hf⟩
theorem head_37:flat z37=form ++ writeLane 5539 5520 ++ writeLane 5518 5521 ++ bump:=by rfl
theorem head_38:flat z38=search ++ correct:=by rfl
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairTarget
section SourceOrdinaryKSRepairStep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def Changed (M N:Mem) (r:Data) (l:Lanes) := ∀ a:Slot,∀ c:Nat,c < 96 →
    view N (ix a) c=view M (ix a) c + if c=l.val then embed (r.e l a) else 0
theorem patched {U V:Mem} (hs:Selection r x p i j) (hq:Root r i j p q)
    (h1:Keep M U Scratch)
    (h2:Patch U V i l (alpha r i j p q l))
    (h3:Patch V N j l (beta r i j p q l)):Changed M N r l:=by
  intro a c hc
  rw [h3 _ _ hc,h2 _ _ hc,view_eq h1,add_assoc]
  by_cases he:c=l.val
  · simp only [he,and_true,hs.exact hq,ite_true,map_add,apply_ite embed,map_zero]
  simp only [he,and_false,ite_false,add_zero]
theorem WW_subset : ∀ k,WW (cell i l.val) k→affects k:=by
  rintro k (rfl|rfl|rfl)
  · left;unfold Scratch;decide
  · left;unfold Scratch;decide
  right
  exact ⟨i,by unfold cell;exact Nat.le_add_right _ _,by unfold cell;lia⟩
theorem WW_keep (hf:Keep M N (WW (cell i l.val))) (a:Nat) (ha:Needed a) :
    rd N a=rd M a:=by
  unfold Needed slots ptr at ha
  exact hf _ (by omega) (by unfold WW cell rhsBase;omega)
theorem write_step (h:Good s.M) (hs:Selection r x p i j) (hq:Root r i j p q)
    (hp:Params s.M r i j p q) (ht:Taps s.M i j l.val)
    (hr:Row s.M (synd+12*l.val) (r.syn l)) :
    let u:=step I z37 s
    Shift s.M u.M affects∧Params u.M r i j p q∧Taps u.M i j (l.val+1) ∧
      Changed s.M u.M r l:=by
  obtain ⟨h1,ha,hb⟩:=calc_spec (I:=I) h hp ht.lane hr
  have h1':Keep _ _ Scratch:=h1.frame.simple (by unfold Scratch CWrites;intro;lia)
  have ht1:=ht.move (N:=_) (fun _ hk => h1.frame _ (by unfold ptr at hk;lia)
    (by unfold CWrites;unfold ptr at hk;omega))
  obtain ⟨h2,hu⟩:=patch_spec (I:=I) h1.ok (.inl rfl) ht1.left ht1.high ha
  have ht2:=ht1.move (N:=_) (fun _ hk => WW_keep h2.frame _ (.inl hk))
  rw [← h2.frame 5518 (by decide) (by unfold WW cell rhsBase;lia)] at hb
  obtain ⟨h3,hv⟩:=patch_spec (I:=I) h2.ok (.inr rfl) ht2.right ht2.high hb
  have ht3:=ht2.move (N:=_) (fun _ hk => WW_keep h3.frame _ (.inl hk))
  obtain ⟨h4,ht4⟩:=bump_spec (I:=I) h3.ok ht3
  have h4':Keep _ _ Scratch:=h4.frame.simple (by unfold Scratch BW ptr;intro;lia)
  have hc:=patched hs hq h1' hu hv
  rw [step_run,head_37,append,append,append]
  refine ⟨⟨h4.ok,?_⟩,hp.move ?_,ht4,?_⟩
  · exact (((h1'.simple (X:=affects) (fun _ h => .inl h)).add (h2.frame.simple WW_subset)).add
      (h3.frame.simple WW_subset)).add (h4'.simple (fun _ h => .inl h))
  · intro k hk
    exact (h4.frame k (by unfold slots at hk;lia)
       (by unfold BW ptr; unfold slots at hk;lia)).trans
      ((WW_keep h3.frame _ (.inr hk)).trans ((WW_keep h2.frame _ (.inr hk)).trans
        (h1.frame _ (by unfold slots at hk;lia) (by unfold CWrites;unfold slots at hk;omega))))
  intro a c hc'
  rw [view_eq h4',hc a c hc']
def Filled (M N:Mem) (r:Data) (n:Nat) :=
  (∀ a:Slot,∀ l:Lanes,view N (ix a) l.val=view M (ix a) l.val +
      if l.val<n then embed (r.e l a) else 0) ∧
    (∀ a:Slot,∀ c:Nat,75≤c→c < 96→view N (ix a) c=view M (ix a) c)
theorem Filled.next {U:Mem} (hh:Filled M U r l.val) (hc:Changed U N r l) :
    Filled M N r (l.val+1):=by
  constructor
  · intro a b
    rw [hc _ _ (by lia),hh.1 a b]
    by_cases he:b.val=l.val
    · obtain rfl:b=l:=Fin.ext he
      simp
    simp only [he,ite_false,add_zero,show (b.val<l.val+1)↔(b.val<l.val) by lia]
  intro a c hn hu
  rw [hc _ _ hu,hh.2 _ _ hn hu,ite_eq_right (by lia),add_zero]
theorem Filled.move (hh:Filled M N r n) {O:Mem} (hf : ∀ i,256≤ i→ rd O i=rd N i) :
    Filled M O r n:=by
  have hk:Keep N O Scratch:=fun _ hi _ => hf _ hi
  exact ⟨fun a l => (view_eq hk _ _).trans (hh.1 a l),
    fun a c h h' => (view_eq hk _ _).trans (hh.2 a c h h')⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairStep
section SourceOrdinaryKSRepairLoop
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
def finalWrites (k:Nat):=Writes k∨outArea k
theorem write_loop (h:Good s.M) (hs:Selection r x p i j) (hq:Root r i j p q)
    (hp:Params s.M r i j p q) (ht:Taps s.M i j 0)
    (hn:rd s.M 5302=toWord 75) (hh:Table r s.M) :
    let u:=step I (.repeatK 201 5302 75 z37) s
    Shift s.M u.M affects∧Filled s.M u.M r 75:=by
  let R:=fun n M => Params M r i j p q∧Taps M i j n∧Filled s.M M r n
  have hi:R 0 s.M:=⟨hp,ht,fun _ _ => by simp,fun _ _ _ _ => rfl⟩
  have hm (n:Nat) (M N:Mem) (hf : ∀ k,256≤k→ rd N k=rd M k)
      (hr:R n M):R n N :=
    ⟨hr.1.move (fun _ h => hf _ (by unfold slots at h;lia)),
      hr.2.1.move (fun _ h => hf _ (by unfold ptr at h;lia)),hr.2.2.move hf⟩
  have hstep (n:Nat) (u:St) (hn:n < 75) (hu:Shift s.M u.M affects)
      (hr:R n u.M):Shift u.M (step I z37 u).M affects∧R (n+1) (step I z37 u).M:=by
    let l:Lanes:=⟨n,hn⟩
    have hv:Row u.M (synd+12*l.val) (r.syn l):=by
      apply (hh.2 l).move
      intro k ha _
      apply hu.frame _ (by unfold synd at ha;lia)
      rintro (hw|⟨j,_,hj⟩)
      · unfold Scratch at hw;unfold synd at ha;lia
      unfold rhsBase at hj;unfold synd at ha;lia
    obtain ⟨hs',hp',ht',hc⟩:=write_step (I:=I) hu.ok hs hq hr.1 hr.2.1 hv
    exact ⟨hs',hp',ht',hr.2.2.next hc⟩
  obtain ⟨hs',_,_,hf⟩:=iterate (I:=I) (p:=z37) (c:=201) (W:=affects) h
    (by decide) (by decide) (by decide) (by decide) hn R hm hi hstep
  exact ⟨hs',hf⟩
theorem Filled.prepend {U:Mem} (hf:Filled U N r n) (hk:Keep M U Writes) :
    Filled M N r n:=by
  have he (j:Pos) (c:Nat) (hc:c<96):view U j c=view M j c:=by
    unfold view lane
    rw [hk _ (by unfold rhsBase;exact Bounds.offset (by decide)) (by unfold Writes Scratch rhsBase keys;lia)]
  refine ⟨fun a l => ?_,fun a c h h' => ?_⟩
  · rw [hf.1 a l,he _ _ (by lia)]
  rw [hf.2 a c h h',he _ _ h']
theorem step_single (I:Array Word) (p:Op) (s:St) :
    run I [p] s=step I p s:=by unfold run step;rfl
theorem correct_spec (h:Good s.M) (ht:Table r s.M) (ha:Active r x p) (hl:Lock r x p s.M) :
    let u:=run I correct s
    Shift s.M u.M affects∧Filled s.M u.M r 75:=by
  obtain ⟨h1,i,j,hs,hp⟩:=orient_spec (I:=I) h ht ha hl
  obtain ⟨h2,hc⟩:=labels_spec (I:=I) h1.ok (ht.next h1.frame.wide) hp
  have h12:=h1.frame.add h2.frame
  obtain ⟨h3,hc',hv⟩:=vectors_spec (I:=I) h2.ok (ht.next h12.wide) hc
  have h13:=h12.add h3.frame
  obtain ⟨h4,q,hq,hp',hi,hj⟩:=denominator_spec (I:=I) h3.ok (ht.next h13.wide) hc' hv
  obtain ⟨h5,htap,hn⟩:=target_spec (I:=I) h4.ok hi hj
  have h15:=(h13.add h4.frame).add (h5.frame.simple (by unfold Scratch TW ptr;intro;lia))
  have hp'':=hp'.move (N:=_) (fun _ hk => h5.frame _ (by unfold slots at hk;lia)
    (by unfold TW ptr; unfold slots at hk;lia))
  obtain ⟨h6,hf⟩:=write_loop (I:=I) h5.ok hs hq hp'' htap hn (ht.next h15.wide)
  rw [correct,append,append,append,append,append,step_single]
  exact ⟨⟨h6.ok,(h15.simple (fun _ hw => .inl hw)).add h6.frame⟩,hf.prepend h15.wide⟩
theorem active_spec (h:Good s.M) (ht:Table r s.M) (ha:Active r x p) (hr:Ready s.M x p) :
    let u:=step I z38 s
    Shift s.M u.M finalWrites∧Filled s.M u.M r 75:=by
  obtain ⟨h1,hl⟩:=search_spec (I:=I) h ht ha hr
  obtain ⟨h2,hf⟩:=correct_spec (I:=I) h1.ok (ht.next h1.frame) ha hl
  rw [step_run,head_38,append]
  exact ⟨h1.merge h2 (by unfold finalWrites affects Writes;tauto),hf.prepend h1.frame⟩
def solve:=before ++ [.branch 5507 z38 z2]
theorem solve_spec (h:Good s.M) (ht:Table r s.M) :
    let u:=run I solve s
    Shift s.M u.M finalWrites∧Filled s.M u.M r 75:=by
  obtain ⟨h1,hh⟩:=begin_scan (I:=I) h ht
  rw [solve,append]
  rcases hh with ⟨hz,he⟩|⟨hn,x,p,ha,hr⟩
  · rw [branch_zero hz,skip h1.ok]
    refine ⟨⟨h1.ok,h1.frame.wide.simple (fun _ h => .inl h)⟩,?_,?_⟩
    · intro a l
      simp only [view_eq h1.frame,he l,Pi.zero_apply,map_zero,ite_self,add_zero]
    intro a c _ _
    exact view_eq h1.frame _ _
  rw [branch_set hn]
  obtain ⟨h2,hf⟩:=active_spec (I:=I) h1.ok (ht.next h1.frame.wide) ha hr
  exact ⟨h1.merge h2 (fun _ h => h.elim (fun h => .inl (.inl h)) id),hf.prepend h1.frame.wide⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairLoop
section SourceOrdinaryKSRepairComplete
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Cure
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical
open scoped Classical
noncomputable section
set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Repair
variable {I:Array Word} {s u v:St} {M N:Mem} {x y:H} {W X:Nat→Prop}
variable {a b d i j k n addr:Nat}
variable {r:Data} {x:Vec} {p:Axis}
attribute [local irreducible] semXIR run step
variable {i j:Pos} {q:Axis} {l:Lanes}
theorem head_repair :
    flat Repair.repair=flat (Copies.copy Copies.backup Copies.hold false) ++ solve:=by rfl
theorem restored (h:Good s.M) (ht:Table r s.M) :
    let t:=semXIR I (Copies.copy Copies.backup Copies.hold false).ir s
    Good t.M∧Table r t.M:=by
  obtain ⟨hi,hf,_⟩:=Copies.restore I h.inv h.room h.one
  have hk:=h.extend hi (size_sem ..) (W:=fun k => ¬Copies.outside k ∨
    Copies.hold≤k∧k < Copies.hold+Copies.length)
    (fun k _ hx => hf _ (by tauto) (by lia))
    (by unfold protectedReg Copies.outside Copies.hold; intro;omega)
  refine ⟨hk.ok,?_,?_⟩
  · intro i
    apply (ht.1 i).move
    intro k ha _
    exact hf k (Copies.high (by unfold ds at ha;lia))
      (by unfold Copies.hold Copies.length; unfold ds at ha;lia)
  intro l
  apply (ht.2 l).move
  intro k ha _
  exact hf k (Copies.high (by unfold synd at ha;lia))
    (by unfold Copies.hold Copies.length; unfold synd at ha;lia)
theorem repair_spec (h:Good s.M) (ht:Table r s.M) :
    let t:=semXIR I (Copies.copy Copies.backup Copies.hold false).ir s
    let u:=semXIR I Repair.repair.ir s
    Shift t.M u.M finalWrites ∧
    (∀ a:Slot,∀ l:Lanes,view u.M (ix a) l.val=view t.M (ix a) l.val + embed (r.e l a)) ∧
    (∀ a:Slot,∀ c:Nat,75≤c→c < 96→view u.M (ix a) c=view t.M (ix a) c):=by
  obtain ⟨hh,hr⟩:=restored (I:=I) h ht
  obtain ⟨hu,hf,hg⟩:=solve_spec (I:=I) hh hr
  rw [flat_eq I Repair.repair s,head_repair,append,← flat_eq]
  refine ⟨hu,fun a l => ?_,hg⟩
  exact (hf a l).trans (by rw [ite_eq_left l.isLt])
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Cure
end SourceOrdinaryKSRepairComplete
section SourceHybridDecoderPower
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Power
open RecursionFast Lvm.X Lvm6.X Tiny
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
variable {M N:Mem} {s t:St} {I:Array Word} {j c i a b p q n:Nat}
def mul (r:Nat):List Prim :=
  [.op .clmul 6072 6072 r,.op .shr 6066 6072 3007,.op .clmul 6066 6066 3010,
    .op .shr 6066 6066 3008,.op .clmul 6066 6066 3009,.op .xor 6072 6072 6066]
def seq (r:Nat):=(mul 6072 ++ mul r) ++ [.op .sub 6056 6056 3006]
def round (r:Nat):=Op.block (seq r)
def loop (r c:Nat):=Op.repeatK c 6056 30 (round r)
def safe (i:Nat):=i≠6056∧i≠6066∧i≠6072
theorem mult (M:Mem) (r:Nat) (h:Ready M) :
    let N:=runPrims (mul r) M
    Ready N∧rd N 6072=mul32 (rd M 6072) (rd M r) ∧
      ∀ i,i≠6066→i≠6072→ rd N i=rd M i:=by
  have hs:=h.size
  refine ⟨h.block (by simp +decide [mul,Tiny.frozen,Prim.dst]),?_,?_⟩
  · simp (disch:=first | decide | ((try simp only [size_set]);refine Bounds.below hs ?_;decide)) only
      [mul,runPrims_cons,runPrims_nil,Prim.run,rd_set_self,rd_set_ne,h.r31,h.r33,h.m1,h.m2]
    rfl
  · intro i h1 h2
    simp only [mul,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm h1),rd_set_ne (Ne.symm h2)]
theorem run_round (M:Mem) (r:Nat) (h:Ready M) (hr:safe r) :
    let N:=runPrims (seq r) M
    Ready N∧rd N 6072=mul32 (mul32 (rd M 6072) (rd M 6072)) (rd M r) ∧
      ∀ i,safe i→ rd N i=rd M i:=by
  obtain ⟨hv,hv',hf⟩:=mult M 6072 h
  obtain ⟨hw,hw',hg⟩:=mult _ r hv
  have hrun:runPrims (seq r) M=runPrims [.op .sub 6056 6056 3006] (runPrims (mul r) (runPrims (mul 6072) M)):=by
    simp only [seq,runPrims,List.foldl_append]
  rw [hrun]
  refine ⟨hw.block (by simp +decide [Tiny.frozen,Prim.dst]),?_,?_⟩
  · rw [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (by decide),hw',hv',hf r hr.2.1 hr.2.2]
  · intro i hi
    rw [runPrims_cons,runPrims_nil,Prim.run,rd_set_ne (Ne.symm hi.1),
      hg i hi.2.1 hi.2.2,hf i hi.2.1 hi.2.2]
theorem run (I:Array Word) (r:Nat) (h:Ready s.M) (hr:safe r) (hr':256≤r)
    (hc:200≤c) (hc':c < 230)
    (h0:rd s.M 6072=rd s.M r) (hn:rd s.M 6056=toWord 30) :
    let u:=semXIR I (loop r c).ir s
    Ready u.M∧rd u.M 6072=power32 (rd s.M r) 30 ∧
      ∀ i,256≤ i→safe i→ rd u.M i=rd s.M i:=by
  exact run_loop I (round r) (fun j N => rd N 6072=power32 (rd s.M r) j ∧
    ∀ i,256≤ i→safe i→ rd N i=rd s.M i) h hc hc' (by decide)
    (by decide) (by decide) hn ⟨h0,fun _ _ _ => rfl⟩
    (fun j M N h hf => ⟨(hf _ (by decide)).trans h.1,
      fun i hi he => (hf i hi).trans (h.2 i hi he)⟩) (by
      intro j t hj ht hstep
      obtain ⟨hv,hw,hf⟩:=run_round t.M r ht hr
      simp only [round,Op.ir,semXIR]
      refine ⟨hv,?_,fun i hi he => (hf i he).trans (hstep.2 i hi he)⟩
      rw [hw,hstep.1,hstep.2 _ hr' hr,power32])
theorem inverse (I:Array Word) (r:Nat) (h:Ready s.M) (hr:safe r) (hr':256≤r)
    (hc:200≤c) (hc':c < 230)
    (h0:rd s.M 6072=rd s.M r) (hn:rd s.M 6056=toWord 30) :
    let u:=semXIR I (loop r c).ir s
    let N:=runPrims (mul 6072) u.M
    Ready N∧rd N 6072=inv32 (rd s.M r) ∧
      ∀ i,256≤ i→safe i→ rd N i=rd s.M i:=by
  obtain ⟨hv,hw,hf⟩:=run I r h hr hr' hc hc' h0 hn
  obtain ⟨hu,hh,hg⟩:=mult _ 6072 hv
  refine ⟨hu,?_,fun i hi he => (hg i he.2.1 he.2.2).trans (hf i hi he)⟩
  rw [hh,hw];rfl
end Lvm6.Hybrid.Decoder.Walk.Dense.Power
end SourceHybridDecoderPower
section SourceOrdinaryKSDual
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
open RecursionFast Lvm.X Lvm6.X Quad Quad.Outer Quad.Tasks.Inner.Physical Cure
open scoped Classical
noncomputable section
set_option maxRecDepth 6400
set_option maxHeartbeats 950000
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {x y:H} {W X:Nat→Prop}
variable {a b c d i j k m n r addr:Nat} {p q v:Cure.Vec}
attribute [local irreducible] semXIR run step
def base:=9938403328
def constReg (i:Nat):=i=3017∨i=6000∨i=6001∨i=6002∨i=6040∨i=6309
structure Regs (M:Mem):Prop extends Good M where
  mask:rd M 3017=0xffffffff
  matrix:rd M 6000=toWord matrixBase
  goals:rd M 6001=toWord 68096
  dim:rd M 6002=toWord 65536
  pitch:rd M 6040=toWord 32768
  held:rd M 6309=toWord 16096
theorem Regs.ready (h:Regs M):Tiny.Ready M :=
  ⟨h.inv,h.room,h.one,h.a,h.b,h.pol,h.bar,h.zero,h.half,h.mask,h.five⟩
theorem Regs.move (h:Regs M) (hg:Good N) (hf : ∀ k,constReg k→ rd N k=rd M k):Regs N :=
  ⟨hg,(hf _ (by unfold constReg;decide)).trans h.mask,(hf _ (by unfold constReg;decide)).trans h.matrix,
   (hf _ (by unfold constReg;decide)).trans h.goals,(hf _ (by unfold constReg;decide)).trans h.dim,
   (hf _ (by unfold constReg;decide)).trans h.pitch,(hf _ (by unfold constReg;decide)).trans h.held⟩
theorem Regs.via (h:Regs M) (hf:Shift M N W) (hu : ∀ k,W k → ¬ constReg k):Regs N :=
  h.move hf.ok (fun k hk => hf.frame k (by unfold constReg at hk;omega) (fun hw => hu k hw hk))
theorem collect (h:Regs s.M) (hc:200≤c) (hc':c < 230)
    (ha:256≤a) (hn:n≤k) (hk:k < 2^64) (he:rd s.M a=toWord n)
    (hW : ∀ k,W k → ¬ constReg k ∧ ¬protectedReg k) (op:Op)
    (R:Nat→Mem→Prop) (h0:R 0 s.M)
    (hm : ∀ j M N,R j M→Tiny.Pres M N→R j N)
    (go : ∀ j (u:St),j < n→Regs u.M→Keep s.M u.M W→R j u.M →
      Shift u.M (step I op u).M W∧R (j+1) (step I op u).M) :
    let u:=step I (.repeatK c a k op) s
    Shift s.M u.M W∧R n u.M:=by
  let P:=fun j M => Keep s.M M W∧R j M
  have next {M:Mem} (hg:Tiny.Ready M) (hf:Keep s.M M W):Regs M:=by
    have hh:Good M:=⟨hg.inv,hg.size,hg.one,hg.r31,hg.r33,hg.m1,hg.m2,hg.zero,hg.rot,hg.five,
      (hf _ (by decide) (fun hw => (hW _ hw).2 (by unfold protectedReg;decide))).trans h.width,
      (hf _ (by decide) (fun hw => (hW _ hw).2 (by unfold protectedReg;decide))).trans h.rhs,
      (hf _ (by decide) (fun hw => (hW _ hw).2 (by unfold protectedReg;decide))).trans h.stride⟩
    exact h.via ⟨hh,hf⟩ (fun k hw => (hW k hw).1)
  obtain ⟨hu,hf,hr⟩:=Tiny.run_loop (c:=c) I op P h.ready hc hc' ha hn hk he
    ⟨fun _ _ _ => rfl,h0⟩ (fun j M N h hf =>
      ⟨fun i hi hw => (hf i hi).trans (h.1 i hi hw),hm _ _ _ h.2 hf⟩) (by
      rintro j u hj hu ⟨hf,hr⟩
      obtain ⟨hk,hr'⟩:=go j u hj (next hu hf) hf hr
      unfold step at hk hr'
      have hg:=hf.add hk.frame
      exact ⟨(h.via ⟨hk.ok,hg⟩ (fun k hw => (hW k hw).1)).ready,hg,hr'⟩)
  unfold step
  exact ⟨⟨(next hu hf).toGood,hf⟩,hr⟩
theorem get_spec (h:Good s.M) (hd:tmp d)
    (ha:rd s.M a=toWord addr) (hu:addr < 2^34) :
    let u:=run I [.load d a] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=rd s.M addr:=by
  have hs:=h.room
  unfold tmp at hd
  constructor
  · apply shifted h
    · have hd':Op.available d=true:=by unfold Op.available;exact decide_eq_true (by lia)
      simp [Op.check,hd']
    · intro i _ hi
      simp (disch:=first | decide | exact Ne.symm hi | (intro eq;apply hi;rw [← eq];decide) | omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,rd_set_ne]
    · unfold protectedReg; intro;omega
  simp (disch:=first | decide | omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,
      rd_set_self,ha,toNat_toWord]
theorem save_spec (h:Good s.M) (hd:tmp d)
    (ha:rd s.M 5313=toWord addr) (hl:65536≤addr) (hu:addr < 2^34) :
    let u:=run I [.store 5313 d] s
    Shift s.M u.M (fun i => i=addr)∧rd u.M addr=rd s.M d:=by
  have hs:=h.room
  unfold tmp at hd
  have hz (i:Nat) (hi:256≤ i):=rd_storeM h.inv (v:=d) (i:=i)
    ha (by unfold regs;exact Nat.le_trans (by decide) hl) (Nat.lt_trans hu (by decide)) (Nat.lt_of_lt_of_le hu hs) (by decide) (by unfold cTmp;exact Bounds.above hd.1)
    (by unfold cTmp;exact Bounds.above hi)
  constructor
  · apply shifted h (by simp +decide [Op.check])
    · intro i hi hn
      simp (disch:=first | decide | exact Ne.symm hn | (intro eq;apply hn;rw [← eq];decide) | omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,
        semXIR,hz,ite_false,show i≠addr by omega]
    · unfold protectedReg;intro;omega
  simp (disch:=first | decide | omega) only [run,List.foldl_cons,List.foldl_nil,Op.ir,semXIR,hz,ite_true]
theorem inc_spec (h:Good s.M) (hd:tmp d) (ha:rd s.M d=toWord n) :
    let u:=run I [inc d] s
    Shift s.M u.M (fun i => i=d)∧rd u.M d=toWord (n+1):=by
  obtain ⟨hh,he⟩:=prim_spec (I:=I) (a:=d) (b:=3006) .add h hd
  rw [inc,plus]
  refine ⟨hh,?_⟩
  rw [he,ha,h.one]
  exact toWord_add n 1
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Adjoint
end SourceOrdinaryKSDual
section SourceRHSInterface
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
structure Regs (M:Mem):Prop extends adj:Adjoint.Regs M where
  grid:rd M 5001=toWord 6400
  three:rd M 5203=toWord 3
  sixteen:rd M 5216=toWord 16
  halfBlock:rd M 5232=toWord 32
  stepR:rd M 5248=toWord 48
  edge:rd M 5263=toWord 63
  block:rd M 5264=toWord 64
  sol:rd M 6101=toWord solutionBase
  slice:rd M 6117=toWord 32
  hold:rd M 6311=toWord Tiny.origin
def base (up:Bool) (a:Nat):=if up then 65472-a else a
def ticks (I:Array Word) (n:Nat) (s:St):=iterL (semXIR I Reconstruct.z40.ir) 200 n s
def A (M:Mem) (i j:Nat):=eval32 (lane M (matrixBase+32768*i) j)
def Y (M:Mem) (i l:Nat):=eval32 (lane M (solutionBase+48*i) l)
def Hld (M:Mem) (i l:Nat):=eval32 (lane M (Tiny.origin+48*i) l)
def safe (k:Nat):=k=6115∨k=6007∨k=5237∨k=5238∨k=5241∨k=6003∨k=6004∨65536≤k
structure Cursor (M:Mem) (up:Bool) (dstRow srcRow r l:Nat):Prop extends Regs M where
  active:rd M 6011=1
  mode:rd M 6102=1
  dir:rd M 6105=toWord up.toNat
  dst:rd M 6103=toWord dstRow
  src:rd M 6104=toWord srcRow
  offset:rd M 6106=toWord r
  col:rd M 6107=toWord l
  start:rd M 5160=0
  idx:rd M 6080=0
  more:rd M 6048=0
structure Held (M:Mem) (dstRow srcRow l:Nat):Prop extends Regs M where
  active:rd M 6011=1
  mode:rd M 6102=2
  dst:rd M 6303=toWord dstRow
  src:rd M 6307=toWord srcRow
  col:rd M 6304=toWord l
  start:rd M 5160=0
  off:rd M 6301=toWord 68096
  limit:rd M 6302=toWord 16096
  target:rd M 6300=toWord Tiny.origin
def afterDiag (M:Mem) (up:Bool) (a:Nat) :=
  if a+64=65536 then
    if up then Held M 0 0 0 else Cursor M true 0 0 0 0
  else Cursor M up (a+64) 0 0 0
def diagTerm (M N:Mem) (up:Bool) (a i l:Nat) :=
  if up then ∑ j∈Finset.range 64,if i≤j then A M (a+i) (a+j)*Y N (a+j) l else 0
  else Y N (a+i) l + ∑ j∈Finset.range i,A M (a+i) (a+j)*Y N (a+j) l
def Nonzero (M:Mem) := ∀ i,i < 65536→A M i i≠0
def untouched (a n k:Nat):=k < a∨a+n≤k
structure Block (M N:Mem) (up:Bool) (a:Nat):Prop where
  stage:afterDiag N up a
  frame : ∀ k,safe k→untouched (solutionBase+48*base up a) (48*64) k→ rd N k=rd M k
  eqn : ∀ i < 64,∀ l < 96,diagTerm M N up (base up a) i l=Y M (base up a+i) l
def Diagonal:Prop := ∀ (I:Array Word) (s:St) (up:Bool) (a:Nat),
  Cursor s.M up a a 0 0→a+64≤65536→Nonzero s.M →
  ∃ n≤192,Block s.M (ticks I n s).M up a
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSInterface
section SourceRHSStart
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
def altered (k:Nat):=k=5003∨k=6012∨k=6120∨k=6108∨k=6109∨k=6018
theorem Regs.stable (h:Regs M) (hi:Inv N) (hs:N.size=M.size)
    (hf : ∀ k,2560≤k → ¬altered k→ rd N k=rd M k):Regs N:=by
  have hg:=h.toGood.extend hi hs (W:=fun i => i < 2560∨altered i)
    (fun i _ ne => hf i (by lia) (by tauto)) (by unfold protectedReg altered;intro i;omega)
  refine ⟨h.adj.via hg (by unfold altered Adjoint.constReg;intro i;omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    rw [hf _ (by decide) (by unfold altered;decide)]
  all_goals first | exact h.grid | exact h.three | exact h.sixteen | exact h.halfBlock | exact h.stepR | exact h.edge | exact h.block | exact h.sol | exact h.slice | exact h.hold
def initialPhase:=XIR.blk [.op .eq 5003 6102 3006]
def pre:=XIR.seq initialPhase (.ite 5003 z10.ir z11.ir)
theorem nop (I:Array Word) (s:St) (hi:Inv s.M) (hr:2^34≤s.M.size)
    (hz:rd s.M 3015=0):semXIR I z4.ir s=s:=by
  simp only [z4,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,hz,BitVec.xor_zero]
  rw [show (rd s.M 6017 ^^^ 0)=rd s.M 6017 from BitVec.xor_zero,set_rd_self]
structure Prep (M N:Mem) (up:Bool) (a b:Nat):Prop where
  regs:Regs N
  dst:rd N 6108=toWord (base up a)
  src:rd N 6109=toWord (base up b)
  eq:rd N 6018=if a=b then 1 else 0
  frame : ∀ k,256≤k → ¬altered k→ rd N k=rd M k
theorem boot (I:Array Word) (h:Regs s.M) (hm:rd s.M 6102=1)
    (hd:rd s.M 6105=toWord up.toNat) (ha:rd s.M 6103=toWord a)
    (hb:rd s.M 6104=toWord b) (hu:a≤65472) (hv:b≤65472) :
    Prep s.M (semXIR I pre s).M up a b:=by
  have hr:=h.room
  have hi:Inv (semXIR I pre s).M:=inv_sem _ (by
    simp +decide [pre,initialPhase,z10,z8,z9,z11,Op.ir,WF,Prim.dst]) h.inv
  have hf (k:Nat) (hk:256≤k) (hn : ¬altered k):rd (semXIR I pre s).M k=rd s.M k:=by
    unfold altered at hn
    cases up <;>
      simp +decide (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega)) only
        [pre,initialPhase,semXIR,z10,z8,z9,Op.ir,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
         hm,h.one,XOp.eval,hd,ite_false,ite_true]
  have he:XOp.eq.eval (toWord a) (toWord b)=if a=b then 1 else 0:=by
    unfold XOp.eval
    have hh:toWord a=toWord b↔a=b:=by
      refine ⟨fun h => ?_,by rintro rfl;rfl⟩
      simpa only [toNat_toWord (by exact Nat.lt_of_le_of_lt hu (by decide):a<2^64),toNat_toWord (by exact Nat.lt_of_le_of_lt hv (by decide):b<2^64)] using congrArg BitVec.toNat h
    simp only [hh]
  have hs:XOp.sub.eval (toWord 65536) (toWord 64)=toWord 65472:=by decide
  have h₁:=sub_toWord (a:=65472) (b:=a) (by decide) hu
  have h₂:=sub_toWord (a:=65472) (b:=b) (by decide) hv
  refine ⟨h.stable hi (size_sem ..) (fun k hk => hf k (Nat.le_trans (by decide) hk)),?_,?_,?_,hf⟩
  all_goals
    cases up <;>
      simp +decide (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hr;decide))) only
        [pre,initialPhase,semXIR,z10,z8,z9,Op.ir,runPrims_cons,runPrims_nil,Prim.run,rd_set_ne,rd_set_self,
         hm,h.one,hd,h.zero,h.dim,h.block,ha,hb,hs,h₁,h₂,he,ite_false,ite_true,base,
         show XOp.eq.eval 1 1=1 by decide,show ∀ x,XOp.xor.eval x 0=x by simp [XOp.eval]]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSStart
section SourceRHSEnter
namespace Lvm6.Hybrid.Decoder.Walk.Dense.RHS
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Cure
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable {I:Array Word} {s t u:St} {M N O:Mem} {a b c d j k i r l n x y z:Nat} {up:Bool}
open Reconstruct
attribute [local irreducible] semXIR
theorem dispatch (I:Array Word) (h:Regs s.M) (ho:rd s.M 6011=1)
    (hm:rd s.M 6102=1) (hd:rd s.M 6105=toWord up.toNat)
    (ha:rd s.M 6103=toWord a) (hb:rd s.M 6104=toWord b)
    (hu:a≤65472) (hv:b≤65472) (hz:rd s.M 5160=0) :
    ∃ t:St,Prep s.M t.M up a b ∧
      semXIR I z40.ir s=semXIR I (if a=b then z25.ir else z38.ir) t:=by
  let t:=semXIR I pre s
  have ht:Prep s.M t.M up a b:=boot I h hm hd ha hb hu hv
  have hx:rd t.M 5160=0:=(ht.frame _ (by decide) (by unfold altered;decide)).trans hz
  refine ⟨t,ht,?_⟩
  rw [z40,Op.ir,semXIR,ho,ite_eq_right (by decide : ¬(1:Word)=0)]
  change semXIR I (.seq pre (.seq (.ite 5160 z11.ir z4.ir) (.ite 6018 z25.ir z38.ir))) s=_
  rw [semXIR_seq,semXIR_seq]
  change semXIR I _ (semXIR I (.ite 5160 z11.ir z4.ir) t)=_
  rw [semXIR,semXIR,hx,ite_eq_left rfl,nop I _ ht.regs.inv ht.regs.room ht.regs.zero,
    ht.eq]
  by_cases he:a=b <;> simp +decide [he]
theorem diag_go (I:Array Word) (h:Regs s.M) (ho:rd s.M 6011=1)
    (hm:rd s.M 6102=1) (hd:rd s.M 6105=toWord up.toNat)
    (ha:rd s.M 6103=toWord a) (hb:rd s.M 6104=toWord a)
    (hu:a≤65472) (hz:rd s.M 5160=0) :
    ∃ t:St,Prep s.M t.M up a a∧semXIR I z40.ir s=semXIR I z25.ir t:=by
  simpa only [ite_true] using dispatch I h ho hm hd ha hb hu hu hz
end
end Lvm6.Hybrid.Decoder.Walk.Dense.RHS
end SourceRHSEnter
section SourceSeparateRegister
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
noncomputable section
variable {M N:Mem} {s:St} {I:Array Word} {j n a b c r d g:Nat} {B:Nat→Nat→K}
def Grid (M:Mem) (b d:Nat) (B:Nat→Nat→K):Prop :=
  ∀ i < 64,∀ j < 32,eval32 (lane M (b+i*d) j)=B i j
theorem lane_lt (M:Mem) (b j:Nat):(lane M b j).toNat < 2^32 :=
  half_lt _ _
theorem grid_move (h:Grid M b d B) (hb:2560≤b)
    (hf : ∀ v,2560≤v→ rd N v=rd M v):Grid N b d B:=by
  intro i hi j hj
  have hl:lane N (b+i*d) j=lane M (b+i*d) j:=by
    unfold lane; rw [hf _ (Nat.le_trans (Bounds.step hb) (Nat.le_add_right _ _))]
  rw [hl,h i hi j hj]
def BeforeB (M N:Mem) (n:Nat) :=
  ∀ v,v≠7→v≠19→v≠20→(v < 512∨512+32*n≤v)→ rd N v=rd M v
theorem serial_b (I:Array Word) (hi:Inv s.M) (hm:2560≤s.M.size)
    (h16:rd s.M 16=32) (h17:rd s.M 17=0xffffffff)
    (h7:rd s.M 7=toWord b) (h10:rd s.M 10=toWord d)
    (hb:2560≤b) (hu:b+63*d+16≤2^64) (hn:n≤64)
    (hg:Grid s.M b d B) :
    let t:=semXIR I (serial Brow n) s
    rd t.M 7=toWord (b+n*d)∧BeforeB s.M t.M n ∧
    (∀ i < n,∀ j < 32,(rd t.M (Breg i j)).toNat < 2^32∧eval32 (rd t.M (Breg i j))=B i j):=by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact ⟨h7,fun _ _ _ _ _ => rfl,fun _ h => False.elim (by lia)⟩
  | succ n ih =>
    obtain ⟨hp,hf,hv⟩:=ih (by lia)
    let q:=semXIR I (serial Brow n) s
    have hqwf:WF (serial Brow n) :=
      (serial_kernel (a:=133) (b:=133) (n:=n) (f:=Brow) (fun i _ =>
        unpackRow_kernel (src:=7) (base:=Breg i 0) (stride:=10) (count:=16)
          (by decide) (by decide) (by unfold Breg;exact Bounds.offset (by decide)) (by unfold Breg;lia))).wf
    have hq:Inv q.M:=inv_sem I hqwf hi
    have hqz:2560≤q.M.size:=by simp only [q,size_sem];exact hm
    have hqf (v:Nat) (h₁:v≠7) (h₂:v < 19):rd q.M v=rd s.M v :=
      hf v h₁ (Nat.ne_of_lt h₂) (Nat.ne_of_lt (Nat.lt_trans h₂ (by decide))) (.inl (Nat.lt_trans h₂ (by decide)))
    have hmul:=Nat.mul_le_mul_right d (show n≤63 by lia)
    obtain ⟨h7',hl,hr⟩:=unpackRow_spec (s:=q) (r:=7) (a:=b+n*d) (j:=d) (b:=Breg n 0) (n:=16)
      I hq ((hqf 16 (by decide) (by decide)).trans h16) ((hqf 17 (by decide) (by decide)).trans h17)
      (Or.inr rfl) hp ((hqf 10 (by decide) (by decide)).trans h10)
      (Bounds.step hb) (by lia) (by unfold Breg;exact Bounds.offset (by decide)) (by unfold Breg;lia) hqz
    rw [serial,semXIR_seq,Nat.succ_mul n d]
    refine ⟨?_,?_,?_⟩
    · rw [← Nat.add_assoc];exact h7'
    · intro v h₁ h₂ h₃ h₄
      exact (hr _ h₁ h₂ h₃ (by unfold Breg;lia)).trans (hf _ h₁ h₂ h₃ (by lia))
    · intro i h j hj
      by_cases hn':i < n
      · have hneq:=hr (Breg i j) (by unfold Breg;lia) (by unfold Breg;lia)
          (by unfold Breg;lia) (by unfold Breg;lia)
        change rd (semXIR I (Brow n) q).M (Breg i j)=_ at hneq
        change (rd (semXIR I (Brow n) q).M (Breg i j)).toNat < _∧eval32 (rd (semXIR I (Brow n) q).M (Breg i j))=_
        rw [hneq]
        exact hv i hn' j hj
      · have he:i=n:=by lia
        subst i
        have h₀:rd (semXIR I (Brow n) q).M (Breg n j)=lane q.M (b+n*d) j:=hl j hj
        have h₁:lane q.M (b+n*d) j=lane s.M (b+n*d) j:=by
          unfold lane; rw [hf _ (by lia) (by lia) (by lia) (by lia)]
        change (rd (semXIR I (Brow n) q).M (Breg n j)).toNat < _∧eval32 (rd (semXIR I (Brow n) q).M (Breg n j))=_
        rw [h₀,h₁]
        exact ⟨lane_lt ..,hg n (Nat.lt_of_lt_of_le h hn) j hj⟩
def Fresh (M N:Mem) :=
  ∀ v,v≠7→(v < 12∨17 < v)→v≠19→v≠20 →
    (v < 512∨2560≤v)→ rd N v=rd M v
theorem preload (I:Array Word) (hi:Inv s.M) (hm:2560≤s.M.size)
    (h7:rd s.M 7=toWord b) (h10:rd s.M 10=toWord d)
    (hb:2560≤b) (hu:b+63*d+16≤2^64) (hg:Grid s.M b d B) :
    let t:=semXIR I (.seq pre readB) s
    Settings t.M∧Loaded t.M B∧Fresh s.M t.M∧rd t.M 7=toWord (b+64*d):=by
  let q:=semXIR I pre s
  have hq:Inv q.M:=inv_sem I pre_fixed.wf hi
  have hqF (v:Nat) (h:v < 12∨17 < v):rd q.M v=rd s.M v:=by
    simp only [q,pre,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    simp (disch:=first | decide | omega) only [rd_set_ne]
  have hqz:2560≤q.M.size:=by simp only [q,size_sem];exact hm
  have hs:Settings q.M:=by
    simp only [Settings,Prepared,q,pre,semXIR,runPrims_cons,runPrims_nil,Prim.run]
    simp (disch:=first | decide | ((try simp only [size_set]);(refine Nat.lt_of_lt_of_le ?_ hm;decide)))
      only [rd_set_self,rd_set_ne,size_set]
    simp;exact Nat.le_trans (by decide) hm
  have hqG:=grid_move (N:=q.M) hg hb (fun v hv => hqF _ (.inr (Nat.lt_of_lt_of_le (by decide) hv)))
  obtain ⟨hr,hf,hl⟩:=serial_b (b:=b) (d:=d) (n:=64) (s:=q) I hq hqz hs.2.1 hs.2.2
    ((hqF 7 (by decide)).trans h7) ((hqF 10 (by decide)).trans h10) hb hu le_rfl hqG
  rw [semXIR_seq]
  exact ⟨hs.move (N:=(semXIR I readB q).M) (size_sem I _ _)
      (fun v hv ht => hf _ (Bounds.above hv) (Nat.ne_of_lt (Nat.lt_of_le_of_lt ht (by decide))) (Nat.ne_of_lt (Nat.lt_of_le_of_lt ht (by decide))) (.inl (Nat.lt_of_le_of_lt ht (by decide)))),
    hl,fun v ha hb hc hd he => (hf v ha hc hd he).trans (hqF v hb),hr⟩
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateRegister
section SourceSeparateOneRow
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
noncomputable section
variable {M N:Mem} {s:St} {a d c g:Nat} {B:Nat→Nat→K}
def leftValues (M:Mem) (a:Nat) (j:Nat):=eval32 (lane M a j)
structure RowIn (M:Mem) (a d c g:Nat) (B:Nat→Nat→K):Prop where
  inv:Inv M
  room:2560≤M.size
  config:Settings M
  loaded:Loaded M B
  reg6:rd M 6=toWord a
  reg8:rd M 8=toWord c
  reg9:rd M 9=toWord d
  reg11:rd M 11=toWord g
  lowerA:2560≤a
  upperA:a+32≤2^64
  lowerC:2560≤c
  upperC:c+16≤2^64
  fitsC:c+16≤M.size
structure RowOut (M N:Mem) (a d c g:Nat) (B:Nat→Nat→K):Prop where
  reg6:rd N 6=toWord (a+d)
  reg8:rd N 8=toWord (c+g)
  keep : ∀ v,v≠cTmp→v≠6→v≠8→(v < 18∨21 < v)→(v < 64∨128≤v) →
    (v < c∨c+16≤v)→ rd N v=rd M v
  out:Updated M N c (leftValues M a) B 32
def selectC:=XIR.blk [.op .or 20 8 8]
def advanceC:=XIR.blk [.op .add 8 8 11]
theorem select_spec (I:Array Word) (s:St) (h:Inv s.M) :
    rd (semXIR I selectC s).M 20=rd s.M 8 ∧
    ∀ v,v≠20→ rd (semXIR I selectC s).M v=rd s.M v:=by
  have hz:256≤s.M.size:=h.1
  constructor
  · simp [selectC,semXIR,runPrims,Prim.run,XOp.eval,show 20 < s.M.size by exact Bounds.below hz]
  · intro v hv;exact rd_set_ne (Ne.symm hv)
theorem advance_spec (I:Array Word) (s:St) (h:8 < s.M.size) :
    rd (semXIR I advanceC s).M 8=rd s.M 8 + rd s.M 11 ∧
    ∀ v,v≠8→ rd (semXIR I advanceC s).M v=rd s.M v:=by
  exact ⟨rd_set_self h,fun v hv => rd_set_ne (Ne.symm hv)⟩
attribute [local irreducible] semXIR serial pair
theorem initiate (I:Array Word) (h:RowIn s.M a d c g B) :
    let z:=semXIR I selectC (semXIR I Arow s)
    Inv z.M∧Settings z.M∧Left z.M (leftValues s.M a)∧Loaded z.M B ∧
    rd z.M 6=toWord (a+d)∧rd z.M 20=toWord c ∧
    (∀ v,v≠6→v≠19→v≠20→(v < 64∨128≤v)→ rd z.M v=rd s.M v):=by
  let q:=semXIR I Arow s
  let z:=semXIR I selectC q
  have hi:Inv q.M:=inv_sem I (s:=s) (P:=Arow) (unpackRow_kernel (src:=6) (stride:=9) (base:=64) (count:=32) (by decide) (by decide) (by decide) (by decide)).wf h.inv
  have hz:Inv z.M:=inv_sem I (s:=q) (P:=selectC) (by simp [selectC,WF,Prim.dst]) hi
  obtain ⟨h20z,hf⟩:=select_spec I q hi
  obtain ⟨hp,hl,hg⟩:=unpackRow_spec (s:=s) (b:=64) (r:=6) (n:=32) (a:=a) (j:=d) I
    h.inv h.config.2.1 h.config.2.2 (.inl rfl) h.reg6 h.reg9 h.lowerA h.upperA
    le_rfl (by decide) h.room
  have hr (v:Nat) (h6:v≠6) (h19:v≠19) (h20:v≠20) (hr:v < 64∨128≤v) :
      rd z.M v=rd s.M v:=(hf v h20).trans (hg v h6 h19 h20 hr)
  have h8:rd q.M 8=toWord c :=
    (hg 8 (by decide) (by decide) (by decide) (by decide)).trans h.reg8
  have h20:rd z.M 20=toWord c:=h20z.trans h8
  refine ⟨hz,h.config.move (N:=z.M) (by simp only [z,q,size_sem])
    (fun v hv hu => hr _ (Bounds.above hv) (Nat.ne_of_lt (Nat.lt_of_le_of_lt hu (by decide))) (Nat.ne_of_lt (Nat.lt_of_le_of_lt hu (by decide))) (.inl (Nat.lt_of_le_of_lt hu (by decide)))),?_,
    h.loaded.move (N:=z.M) (fun v hv hu => hr _ (Bounds.above hv) (Bounds.above hv) (Bounds.above hv) (.inr (Nat.le_trans (by decide) hv))),
    (hf 6 (by decide)).trans hp,h20,hr⟩
  intro i hv
  have he:rd z.M (Areg i)=lane s.M a i:=(hf _ (by unfold Areg;exact Bounds.after (by decide))).trans (hl i hv)
  rw [he]
  exact ⟨lane_lt ..,rfl⟩
theorem row_ok (I:Array Word) (h:RowIn s.M a d c g B) :
    RowOut s.M (semXIR I row s).M a d c g B:=by
  let z:=semXIR I selectC (semXIR I Arow s)
  let q:=semXIR I (serial pair 16) z
  let t:=semXIR I advanceC q
  have hz:z.M.size=s.M.size:=by simp only [z,size_sem]
  obtain ⟨hi,hs,ha,hb,h6,h20,hf⟩:=initiate (s:=s) I h
  have hqz:q.M.size=s.M.size:=(size_sem I _ _).trans hz
  have hq8:8 < q.M.size:=by rw [hqz];exact lt_of_lt_of_le (by decide) h.room
  obtain ⟨hp,hg,hd⟩:=serial_pair (s:=z) (n:=16) (A:=leftValues s.M a) (B:=B) (c:=c) I
    hi hs ha hb h20 h.lowerC (by rw [hz];exact h.fitsC) h.upperC le_rfl
  have hlo:=h.lowerC
  obtain ⟨h8,htF⟩:=advance_spec I q hq8
  have hqF (v:Nat) (h₀:v≠cTmp) (h₁:v≠6) (h₂:v < 18∨21 < v)
      (h₃:v < 64∨128≤v) (h₄:v < c∨c+16≤v):rd q.M v=rd s.M v :=
    (hg v h₀ h₂ h₄).trans (hf v h₁ (by lia) (by lia) h₃)
  have hqLow (v:Nat) (hv:7≤v) (hu:v < 18):rd q.M v=rd s.M v :=
    hqF v (by unfold cTmp;exact Bounds.above hv) (Bounds.above hv) (.inl hu) (.inl (Nat.lt_trans hu (by decide))) (by lia)
  rw [row,semXIR_seq,semXIR_seq,semXIR_seq]
  change RowOut s.M t.M a d c g B
  refine ⟨(htF _ (by decide)).trans ((hg 6 (by decide) (by decide) (.inl (Nat.lt_of_lt_of_le (by decide) hlo))).trans h6),
    ?_,fun v h₀ h₁ h8 h₂ h₃ h₄ => (htF v h8).trans (hqF v h₀ h₁ h₂ h₃ h₄),?_⟩
  · rw [h8,hqLow 8 (by decide) (by decide),hqLow 11 (by decide) (by decide),h.reg8,h.reg11,toWord_add]
  · intro j hj
    have he:lane t.M c j=lane q.M c j:=by unfold lane;rw [htF _ (Bounds.above (Bounds.step hlo))]
    have he':lane z.M c j=lane s.M c j:=by
      unfold lane;rw [hf _ (Bounds.above (Bounds.step hlo)) (Bounds.above (Bounds.step hlo)) (Bounds.above (Bounds.step hlo)) (.inr (Nat.le_trans (by decide) (Bounds.step hlo)))]
    rw [he,← he']
    exact hd j hj
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateOneRow
section SourceSeparateSweep
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
noncomputable section
variable {M N:Mem} {s:St} {a d c g n cap i j:Nat} {B:Nat→Nat→K}
structure Layout (M:Mem) (a d c g n:Nat):Prop where
  inv:Inv M
  room:2560≤M.size
  reg6:rd M 6=toWord a
  reg8:rd M 8=toWord c
  reg9:rd M 9=toWord d
  reg11:rd M 11=toWord g
  reg23:rd M 23=toWord n
  lowerA:2560≤a
  upperA : ∀ i < n,a+i*d+32≤2^64
  lowerC:2560≤c
  upperC : ∀ i < n,c+i*g+16≤2^64
  fitsC : ∀ i < n,c+i*g+16≤M.size
  stride:16≤g
  apart : ∀ i < n,∀ j < i,a+i*d+32≤c+j*g∨c+j*g+16≤a+i*d
def Outside (c g n v:Nat):Prop := ∀ i < n,v < c+i*g∨c+i*g+16≤v
def FixedReg (v:Nat):=v≠cTmp∧v≠6∧v≠8∧(v < 18∨21 < v) ∧
  (v < 64∨128≤v)∧v≠199
structure Done (M N:Mem) (a d c g n:Nat) (B:Nat→Nat→K):Prop where
  inv:Inv N
  size:N.size=M.size
  config:Settings N
  loaded:Loaded N B
  reg6:rd N 6=toWord (a+n*d)
  reg8:rd N 8=toWord (c+n*g)
  keep : ∀ v,FixedReg v→Outside c g n v→ rd N v=rd M v
  out : ∀ i < n,Updated M N (c+i*g) (leftValues M (a+i*d)) B 32
theorem outside_below {v:Nat} (h:v < c):Outside c g i v:=fun _ _ => .inl (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
theorem ordinary {v:Nat} (h:2560≤v):FixedReg v:=by
  unfold FixedReg cTmp; omega
theorem separated (hg:16≤g) (hj:j < i) (c:Nat):c+j*g+16≤c+i*g:=by
  have h:=Nat.mul_le_mul_right g hj
  rw [Nat.succ_mul] at h
  omega
theorem Done.progress (hl:Layout M a d c g n) (h:Done M N a d c g i B) (hi:i < n) :
    RowIn N (a+i*d) d (c+i*g) g B:=by
  have lo:=hl.lowerC
  exact ⟨h.inv,h.size.symm ▸ hl.room,h.config,h.loaded,h.reg6,h.reg8,
    (h.keep 9 (by unfold FixedReg cTmp;decide) (outside_below (Bounds.below lo))).trans hl.reg9,
    (h.keep 11 (by unfold FixedReg cTmp;decide) (outside_below (Bounds.below lo))).trans hl.reg11,
    by have:=hl.lowerA;exact Bounds.step this,hl.upperA i hi,Bounds.step lo,hl.upperC i hi,by rw [h.size];exact hl.fitsC i hi⟩
theorem Done.unchanged (hl:Layout M a d c g n) (h:Done M N a d c g i B) (hi:i < n) :
    ∀ j < 64,leftValues N (a+i*d) j=leftValues M (a+i*d) j:=by
  intro j hj
  unfold leftValues lane
  rw [h.keep _ (ordinary (by have:=hl.lowerA;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _))) (fun z hz => by
    have:=hl.apart i hi z hz;lia)]
theorem Done.advance (I:Array Word) (hl:Layout M a d c g n) (h:Done M s.M a d c g i B) (hi:i < n) :
    Done M (decS 199 (semXIR I row s)).M a d c g (i+1) B:=by
  let q:=semXIR I row s
  let t:=decS 199 q
  have hq:RowOut s.M q.M (a+i*d) d (c+i*g) g B:=row_ok (s:=s) I (h.progress hl hi)
  have hqi:Inv q.M:=inv_sem I (s:=s) row_kernel.wf h.inv
  have hsz:t.M.size=s.M.size:=(size_decS 199 q).trans (size_sem I _ _)
  have hd (v:Nat) (hv:v≠199):rd t.M v=rd q.M v:=rd_decS (Ne.symm hv) q
  have hc (v:Nat) (hv:FixedReg v) (ho:v < c+i*g∨c+i*g+16≤v):rd t.M v=rd s.M v:=by
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩:=hv
    exact (hd v h₅).trans (hq.keep v h₀ h₁ h₂ h₃ h₄ ho)
  have lo:=hl.lowerC
  change Done M t.M _ _ _ _ _ _
  refine ⟨inv_decS (s:=q) (c:=199) hqi (by decide),hsz.trans h.size,
    h.config.move hsz (fun v h₁ h₂ => hc _ (by unfold FixedReg cTmp;lia) (by lia)),
    h.loaded.move (fun v h₁ h₂ => hc _ (by unfold FixedReg cTmp;lia) (by lia)),
    ?_,?_,?_,?_⟩
  · rw [hd _ (by decide),hq.reg6,Nat.succ_mul,Nat.add_assoc]
  · rw [hd _ (by decide),hq.reg8,Nat.succ_mul,Nat.add_assoc]
  · intro v hv ho
    exact (hc _ hv (ho i (Nat.lt_succ_self _))).trans (h.keep _ hv (fun j hj => ho j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))))
  · intro r hr j hj
    by_cases he:r < i
    · have ht:lane t.M (c+r*g) j=lane s.M (c+r*g) j:=by
        unfold lane
        rw [hc _ (ordinary (Nat.le_trans (Bounds.step lo) (Nat.le_add_right _ _))) (.inl (by have:=separated hl.stride he c;lia))]
      rw [ht];exact h.out r he j hj
    have hh:r=i:=by lia
    subst r
    have ht:lane t.M (c+i*g) j=lane q.M (c+i*g) j:=by
      unfold lane;rw [hd _ (by lia)]
    have hs:lane s.M (c+i*g) j=lane M (c+i*g) j:=by
      unfold lane;rw [h.keep _ (ordinary (Nat.le_trans (Bounds.step lo) (Nat.le_add_right _ _))) (fun z hz =>
        .inr (by have:=separated hl.stride hz c;exact Bounds.step this))]
    have hp:product (leftValues s.M (a+i*d)) B j=product (leftValues M (a+i*d)) B j:=by
      unfold product
      apply Finset.sum_congr rfl
      intro z _
      rw [h.unchanged hl hi z.val z.isLt]
    rw [ht,hq.out j hj,hs,hp]
attribute [local irreducible] entryK semXIR row
theorem sweep (I:Array Word) (hl:Layout s.M a d c g n) (hs:Settings s.M) (hb:Loaded s.M B)
    (hn:n≤cap) (hu:cap < 2^64) :
    Done s.M (semXIR I (rows cap) s).M a d c g n B:=by
  let q:St:=⟨entryK 199 23 (toWord cap) s.M,s.o⟩
  have hsz:q.M.size=s.M.size:=size_entryK ..
  have hf (v:Nat) (hv:v≠199) (ht:v≠cTmp):rd q.M v=rd s.M v :=
    entryK_frame (c:=199) (n:=23) (K:=toWord cap) s.M (Ne.symm hv) (Ne.symm ht)
  have h0:Done s.M q.M a d c g 0 B:=by
    refine ⟨inv_entryK (c:=199) (n:=23) (K:=toWord cap) hl.inv (by decide),hsz,
      hs.move hsz (fun v hv hu => hf _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hu (by decide))) (by unfold cTmp;exact Bounds.above hv)),
      hb.move (fun v hv hu => hf _ (Bounds.above hv) (by unfold cTmp;exact Bounds.above hv)),?_,?_,
      fun v hv _ => hf _ hv.2.2.2.2.2 hv.1,fun i hi => False.elim (by lia)⟩
    · rw [hf 6 (by decide) (by decide),Nat.zero_mul,Nat.add_zero];exact hl.reg6
    · rw [hf 8 (by decide) (by decide),Nat.zero_mul,Nat.add_zero];exact hl.reg8
  have h:=loopK_runLe I (c:=199) (n:=23) (m:=n) (K:=cap) row
    (fun i t => Done s.M t.M a d c g i B) s hl.inv (by decide) (by decide) (by decide)
    (by decide) hl.reg23 hn hu h0 (fun j t hj h => Done.advance (s:=t) (i:=j) I hl h hj)
  exact h
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateSweep
section SourceSeparateWorker
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
noncomputable section
variable {M N:Mem} {s:St} {a d c g n b h:Nat} {B:Nat→Nat→K}
structure Load (M:Mem) (b h:Nat) (B:Nat→Nat→K):Prop where
  reg7:rd M 7=toWord b
  reg10:rd M 10=toWord h
  lowerB:2560≤b
  upperB:b+63*h+16≤2^64
  values:Grid M b h B
def Spare (v:Nat):Prop :=
  FixedReg v∧v≠7∧(v < 12∨17 < v)∧(v < 512∨2560≤v)
structure Output (M N:Mem) (a d c g n:Nat) (B:Nat→Nat→K):Prop where
  inv:Inv N
  size:N.size=M.size
  config:Settings N
  loaded:Loaded N B
  reg6:rd N 6=toWord (a+n*d)
  reg8:rd N 8=toWord (c+n*g)
  keep : ∀ v,Spare v→Outside c g n v→ rd N v=rd M v
  out : ∀ i < n,Updated M N (c+i*g) (leftValues M (a+i*d)) B 32
theorem Output.heap {v:Nat} (ho:Output M N a d c g n B)
    (hv:2560≤v) (ha:Outside c g n v):rd N v=rd M v :=
  ho.keep v ⟨ordinary hv,Bounds.above hv,by exact .inr (Nat.lt_of_lt_of_le (by decide) hv),by exact .inr hv⟩ ha
theorem Layout.after_load (hl:Layout M a d c g n) (hi:Inv N) (hz:N.size=M.size)
    (hf:Fresh M N):Layout N a d c g n:=by
  refine ⟨hi,hz.symm ▸ hl.room,?_,?_,?_,?_,?_,hl.lowerA,hl.upperA,hl.lowerC,hl.upperC,
    ?_,hl.stride,hl.apart⟩
  · exact (hf 6 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hl.reg6
  · exact (hf 8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hl.reg8
  · exact (hf 9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hl.reg9
  · exact (hf 11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hl.reg11
  · exact (hf 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hl.reg23
  · rw [hz];exact hl.fitsC
theorem back {Q:Mem} (hl:Layout M a d c g n) (hz:Q.size=M.size)
    (hf:Fresh M Q) (hd:Done Q N a d c g n B):Output M N a d c g n B:=by
  refine ⟨hd.inv,hd.size.trans hz,hd.config,hd.loaded,hd.reg6,hd.reg8,?_,?_⟩
  · intro v hsp ho
    obtain ⟨hfix,h7,hv,hb⟩:=hsp
    have:=hfix.2.2.2.1
    exact (hd.keep _ hfix ho).trans (hf v h7 hv (by lia) (by lia) hb)
  · intro i hi j hj
    have hh (v:Nat) (hv:2560≤v):rd Q v=rd M v :=
      hf _ (Bounds.above hv) (.inr (Nat.lt_of_lt_of_le (by decide) hv)) (Bounds.above hv) (Bounds.above hv) (.inr hv)
    have ha:leftValues Q (a+i*d)=leftValues M (a+i*d):=by
      funext k;unfold leftValues lane;rw [hh _ (by have:=hl.lowerA;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _))]
    have hc:lane Q (c+i*g) j=lane M (c+i*g) j:=by
      unfold lane;rw [hh _ (by have:=hl.lowerC;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _))]
    rw [← ha,← hc];exact hd.out i hi j hj
attribute [local irreducible] semXIR row readB serial
theorem startup_ok (I:Array Word) (hl:Layout s.M a d c g n) (hn:n≤12)
    (hb:Load s.M b h B) :
    let z:=semXIR I startup s
    Output s.M z.M a d c g n B∧rd z.M 7=toWord (b+64*h):=by
  let q:=semXIR I (.seq pre readB) s
  have hz:q.M.size=s.M.size:=size_sem I _ _
  have hq:Inv q.M:=inv_sem I (s:=s) (pre_fixed.seq readB_fixed).wf hl.inv
  obtain ⟨hs,hload,hf,hr⟩:=preload (s:=s) (b:=b) (d:=h) I hl.inv hl.room hb.reg7 hb.reg10
    hb.lowerB hb.upperB hb.values
  have hd:=sweep (s:=q) (n:=n) (cap:=12) I (hl.after_load hq hz hf) hs hload hn (by decide)
  have h₇:=(hd.keep 7 (by unfold FixedReg cTmp;decide)
    (outside_below (by have:=hl.lowerC;exact Bounds.below this))).trans hr
  rw [startup,semXIR_seq,semXIR_seq]
  have hq':q=semXIR I readB (semXIR I pre s):=semXIR_seq I _ _ _
  rw [← hq']
  exact ⟨back hl hz hf hd,h₇⟩
theorem worker_first (I:Array Word) (hl:Layout s.M a d c g n) (hn:n≤12)
    (hb:Load s.M b h B) (h24:rd s.M 24≠0) :
    let z:=semXIR I worker s
    Output s.M z.M a d c g n B∧rd z.M 7=toWord (b+64*h):=by
  rw [worker,semXIR,ite_eq_right h24]
  exact startup_ok I hl hn hb
theorem worker_next (I:Array Word) (hl:Layout s.M a d c g n) (hn:n≤13)
    (hs:Settings s.M) (hb:Loaded s.M B) (h24:rd s.M 24=0) :
    Done s.M (semXIR I worker s).M a d c g n B:=by
  rw [worker,semXIR,ite_eq_left h24]
  exact sweep I hl hs hb hn (by decide)
theorem worker_ok (I:Array Word) (hl:Layout s.M a d c g n)
    (hgo:if rd s.M 24=0 then n≤13∧Settings s.M∧Loaded s.M B
      else n≤12 ∧ ∃ b h,Load s.M b h B) :
    Output s.M (semXIR I worker s).M a d c g n B:=by
  split at hgo
  · rename_i h24
    obtain ⟨hn,hs,hb⟩:=hgo
    have hd:=worker_next I hl hn hs hb h24
    exact ⟨hd.inv,hd.size,hd.config,hd.loaded,hd.reg6,hd.reg8,
      fun v hv => hd.keep v hv.1,hd.out⟩
  · rename_i h24
    obtain ⟨hn,b,h,hb⟩:=hgo
    exact (worker_first I hl hn hb h24).1
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateWorker
section SourceSeparateStrips
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
variable {M N P:Mem} {s:St} {a d c g n m k i j:Nat} {B:Nat→Nat→K}
structure Region (a d c g n:Nat):Prop where
  lowerA:65536≤a
  lowerC:65536≤c
  stride:16≤g
  apart : ∀ i < n,∀ j < i,a+i*d+32≤c+j*g∨c+j*g+16≤a+i*d
structure Effect (M N:Mem) (a d c g n:Nat) (B:Nat→Nat→K):Prop where
  keep : ∀ v,65536≤v→Outside c g n v→ rd N v=rd M v
  out : ∀ i < n,Updated M N (c+i*g) (leftValues M (a+i*d)) B 32
theorem Output.effect (h:Output M N a d c g n B):Effect M N a d c g n B :=
  ⟨fun v hv => h.heap (v:=v) (Nat.le_trans (by decide) hv),h.out⟩
theorem Done.effect (h:Done M N a d c g n B):Effect M N a d c g n B :=
  ⟨fun v hv => h.keep v (ordinary (Nat.le_trans (by decide) hv)),h.out⟩
def Same (M N:Mem) := ∀ v,65536≤v→ rd N v=rd M v
theorem shifted (a d n i:Nat):a+n*d+i*d=a+(n+i)*d:=by rw [Nat.add_mul,Nat.add_assoc]
theorem Effect.later (hr:Region a d c g (n+m)) (he:Effect M N a d c g n B) (hi:i < m) :
    ∀ j < 64,leftValues N (a+(n+i)*d) j=leftValues M (a+(n+i)*d) j:=by
  intro j hj;unfold leftValues lane
  rw [he.keep _ (by have:=hr.lowerA;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)) (fun r h => by
    have:=hr.apart (n+i) (by omega) r (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _));omega)]
theorem Effect.past (hr:Region a d c g (n+m)) (he:Effect N P (a+n*d) d (c+n*g) g m B)
    (hi:i < n) (hj:j < 32) :
    lane P (c+i*g) j=lane N (c+i*g) j:=by
  unfold lane
  rw [he.keep _ (by have:=hr.lowerC;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)) (fun r _ =>
    .inl (by have:=separated hr.stride hi c;lia))]
theorem Effect.extend (hr:Region a d c g (n+m)) (hp:Effect M N a d c g n B)
    (hq:Effect N P (a+n*d) d (c+n*g) g m B):Effect M P a d c g (n+m) B:=by
  constructor
  · intro v hv h
    have hx:Outside (c+n*g) g m v:=by
      intro i hi;rw [shifted];exact h (n+i) (by lia)
    exact (hq.keep v hv hx).trans (hp.keep v hv (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))))
  · intro i hi j hj
    by_cases ht:i < n
    · rw [hq.past hr ht hj];exact hp.out i ht j hj
    obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt ht)
    have hr':r < m:=by lia
    have ho:=hq.out r hr' j hj
    rw [shifted,shifted] at ho
    have he:lane N (c+(n+r)*g) j=lane M (c+(n+r)*g) j:=by
      unfold lane
      rw [hp.keep _ (by have:=hr.lowerC;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _)) (fun u hu =>
        .inr (by have:=separated hr.stride (show u < n+r by exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)) c;exact Bounds.step this))]
    have hv:product (leftValues N (a+(n+r)*d)) B j=product (leftValues M (a+(n+r)*d)) B j:=by
      unfold product
      apply Finset.sum_congr rfl
      intro z _
      rw [hp.later hr hr' z.val z.isLt]
    rw [he,hv] at ho
    exact ho
theorem Effect.worker_next (I:Array Word) (hr:Region a d c g (n+m))
    (hp:Effect M s.M a d c g n B)
    (hl:Layout s.M (a+n*d) d (c+n*g) g m) (hm:m≤13)
    (hs:Settings s.M) (hb:Loaded s.M B) (h24:rd s.M 24=0) :
    Effect M (semXIR I worker s).M a d c g (n+m) B :=
  hp.extend hr (Work.worker_next I hl hm hs hb h24).effect
theorem Effect.transfer (he:Effect M N a d c g n B) (h:Same N P) (hc:65536≤c) :
    Effect M P a d c g n B:=by
  refine ⟨fun v hv ho => (h v hv).trans (he.keep v hv ho),?_⟩
  intro i hi j hj
  have hL:lane P (c+i*g) j=lane N (c+i*g) j:=by unfold lane;rw [h _ (Nat.le_trans (Bounds.step hc) (Nat.le_add_right _ _))]
  rw [hL];exact he.out i hi j hj
theorem Effect.before (he:Effect N P a d c g n B) (h:Same M N) (hr:Region a d c g n) :
    Effect M P a d c g n B:=by
  refine ⟨fun v hv ho => (he.keep v hv ho).trans (h v hv),?_⟩
  intro i hi j hj
  have hL:lane N (c+i*g) j=lane M (c+i*g) j:=by unfold lane;rw [h _ (by have:=hr.lowerC;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _))]
  have hA:leftValues N (a+i*d)=leftValues M (a+i*d):=by
    funext z;unfold leftValues lane;rw [h _ (by have:=hr.lowerA;exact Nat.le_trans (Bounds.step this) (Nat.le_add_right _ _))]
  rw [← hL,← hA];exact he.out i hi j hj
theorem Region.cut (h:Region a d c g n) (hm:m≤n):Region a d c g m :=
  ⟨h.lowerA,h.lowerC,h.stride,fun i hi j hj => h.apart i (Nat.lt_of_lt_of_le hi hm) j hj⟩
theorem strip32 (hr:Region a d c g 32)
    (h₀:Effect M N a d c g 12 B)
    (h₁:Effect N P (a+12*d) d (c+12*g) g 13 B)
    {Q:Mem} (h₂:Effect P Q (a+25*d) d (c+25*g) g 7 B) :
    Effect M Q a d c g 32 B :=
  (h₀.extend (hr.cut (by decide)) h₁).extend hr h₂
theorem strip64 (hr:Region a d c g 64)
    (h₀:Effect M N a d c g 12 B)
    (h₁:Effect N P (a+12*d) d (c+12*g) g 13 B)
    {Q R S:Mem} (h₂:Effect P Q (a+25*d) d (c+25*g) g 13 B)
    (h₃:Effect Q R (a+38*d) d (c+38*g) g 13 B)
    (h₄:Effect R S (a+51*d) d (c+51*g) g 13 B) :
    Effect M S a d c g 64 B :=
  (((h₀.extend (hr.cut (by decide)) h₁).extend (hr.cut (by decide)) h₂).extend
    (hr.cut (by decide)) h₃).extend hr h₄
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateStrips
section SourceSeparateSquare
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical
set_option maxHeartbeats 500000
set_option maxRecDepth 5000
noncomputable section
variable {M N P:Mem} {a b c d h g n:Nat} {B:Nat→Nat→K}
def coeff (M:Mem) (a d i j:Nat):=eval32 (lane M (a+i*d) j)
def Beyond (c g r w v:Nat):Prop := ∀ i < r,v < c+i*g∨c+i*g+w≤v
structure MulAdd (M N:Mem) (a d b h c g r k w:Nat):Prop where
  keep : ∀ v,65536≤v→Beyond c g r w v→ rd N v=rd M v
  out : ∀ i < r,∀ j < 2*w,coeff N c g i j=coeff M c g i j +
    ∑ t:Fin k,coeff M a d i t.val * coeff M b h t.val j
theorem Effect.mulAdd (he:Effect M N a d c g n B) (hb:Grid M b h B) :
    MulAdd M N a d b h c g n 64 16:=by
  refine ⟨he.keep,?_⟩
  intro i hi j hj
  have hprod:product (leftValues M (a+i*d)) B j =
      ∑ t:Fin 64,coeff M a d i t.val * coeff M b h t.val j:=by
    unfold product
    apply Finset.sum_congr rfl
    intro t _
    rw [← hb _ t.isLt j hj];rfl
  rw [← hprod]
  exact he.out i hi j hj
theorem coeff_shift (M:Mem) (a d i j:Nat) :
    coeff M a d i (32+j)=coeff M (a+16) d i j:=by
  unfold coeff lane
  rw [show a+i*d+(32+j)/2=a+16+i*d+j/2 by omega,show (32+j)%2=j%2 by omega]
theorem MulAdd.square (l:MulAdd M N a d b h c g 64 64 16)
    (r:MulAdd N P a d (b+16) h (c+16) g 64 64 16)
    (ha:65536≤a) (hb:65536≤b) (hc:65536≤c) (hg:32≤g)
    (hA : ∀ i < 64,∀ j < 64,a+i*d+32≤c+j*g∨c+j*g+16≤a+i*d)
    (hB : ∀ i < 64,∀ j < 64,b+i*h+32≤c+j*g∨c+j*g≤b+i*h) :
    MulAdd M P a d b h c g 64 64 32:=by
  have left (i:Nat) (hi:i < 64) (j:Nat) (hj:j < 32) :
      coeff P c g i j=coeff N c g i j:=by
    unfold coeff lane
    rw [r.keep _ (Nat.le_trans (Bounds.step hc) (Nat.le_add_right _ _)) (fun z hz => by
      by_cases hzi:z < i
      · have hm:=Nat.mul_le_mul_right g hzi
        rw [Nat.succ_mul] at hm
        lia
      · have hm:=Nat.mul_le_mul_right g (le_of_not_gt hzi)
        lia)]
  have right (i:Nat) (hi:i < 64) (j:Nat) (hj:j < 32) :
      coeff N (c+16) g i j=coeff M (c+16) g i j:=by
    unfold coeff lane
    rw [l.keep _ (by lia) (fun z hz => by
      by_cases hiz:i < z
      · have hm:=Nat.mul_le_mul_right g hiz
        rw [Nat.succ_mul] at hm
        lia
      · have hm:=Nat.mul_le_mul_right g (le_of_not_gt hiz)
        lia)]
  constructor
  · intro v hv ho
    exact (r.keep v hv (fun i hi => by have:=ho i hi;lia)).trans
      (l.keep v hv (fun i hi => by have:=ho i hi;lia))
  · intro i hi j hj
    by_cases hx:j < 32
    · rw [left i hi j hx];exact l.out i hi j hx
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_gt hx)
    rw [coeff_shift,coeff_shift,r.out i hi j (by lia),right i hi j (by lia)]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    have ea:coeff N a d i t.val=coeff M a d i t.val:=by
      unfold coeff lane
      rw [l.keep _ (Nat.le_trans (Bounds.step ha) (Nat.le_add_right _ _)) (fun z hz => by have:=hA i hi z hz;lia)]
    have eb:coeff N (b+16) h t.val j=coeff M (b+16) h t.val j:=by
      unfold coeff lane
      rw [l.keep _ (by lia) (fun z hz => by have:=hB t.val t.isLt z hz;lia)]
    rw [ea,eb,coeff_shift]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparateSquare
section SourceHybridDecoderStrassen
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Strassen
open RecursionFast Lvm.X Lvm6.X
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
def z0:Op := .seq (.seq (.block [.op .xor 5000 5001 3015,.const 6012 2,.op .add 5004 5000 5209]) (.store 5004 3015)) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 3015))
def z1:Op := .block [.op .xor 6017 6017 3015]
def z2:Op := .block [.const 5086 1,.op .mul 5080 5070 5008,.op .add 5080 5080 5071,.op .add 5080 5080 5035,.op .sub 5083 5008 5232,.op .mul 5081 5070 5008,.op .add 5081 5081 5071,.op .add 5081 5081 5038,.op .sub 5084 5008 5232,.op .mul 5082 5070 5015,.op .add 5082 5082 5071,.op .add 5082 5082 5012,.op .sub 5085 5015 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5039,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5042,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5043,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5046,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5046,.op .sub 5099 6068 5232,.op .xor 5110 5012 3015,.op .xor 5111 5020 3015,.op .xor 5112 5043 3015,.op .xor 5113 5015 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z3:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5043,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5046,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5046,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 5008,.op .add 5087 5087 5071,.op .add 5087 5087 5037,.op .sub 5090 5008 5232,.op .mul 5088 5070 5008,.op .add 5088 5088 5071,.op .add 5088 5088 5038,.op .sub 5091 5008 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5012,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 6325,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5046,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5046,.op .sub 5099 6068 5232,.op .xor 5110 5012 3015,.op .xor 5111 5039 3015,.op .xor 5112 6325 3015,.op .xor 5113 5015 3015,.op .xor 5114 6072 3015,.op .xor 5115 6068 3015]
def z4:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 6325,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5046,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5046,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5040,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5042,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5044,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5046,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5046,.op .sub 5099 6068 5232,.op .xor 5110 5035 3015,.op .xor 5111 5020 3015,.op .xor 5112 5044 3015,.op .xor 5113 5008 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z5:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5044,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5046,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5046,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5041,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5039,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5043,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 6325,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 6325,.op .sub 5099 6068 5232,.op .xor 5110 5038 3015,.op .xor 5111 5020 3015,.op .xor 5112 5043 3015,.op .xor 5113 5008 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z6:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5043,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 6325,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 6325,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 5008,.op .add 5087 5087 5071,.op .add 5087 5087 5035,.op .sub 5090 5008 5232,.op .mul 5088 5070 5008,.op .add 5088 5088 5071,.op .add 5088 5088 5036,.op .sub 5091 5008 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5012,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6068,.op .add 5094 5094 5071,.op .add 5094 5094 5043,.op .sub 5097 6068 5232,.op .mul 5095 5070 6068,.op .add 5095 5095 5071,.op .add 5095 5095 5044,.op .sub 5098 6068 5232,.op .mul 5096 5070 6068,.op .add 5096 5096 5071,.op .add 5096 5096 5044,.op .sub 5099 6068 5232,.op .xor 5110 5012 3015,.op .xor 5111 5042 3015,.op .xor 5112 5043 3015,.op .xor 5113 5015 3015,.op .xor 5114 6072 3015,.op .xor 5115 6068 3015]
def z7:Op := .block [.const 5086 1,.op .mul 5080 5070 6068,.op .add 5080 5080 5071,.op .add 5080 5080 5043,.op .sub 5083 6068 5232,.op .mul 5081 5070 6068,.op .add 5081 5081 5071,.op .add 5081 5081 5044,.op .sub 5084 6068 5232,.op .mul 5082 5070 6068,.op .add 5082 5082 5071,.op .add 5082 5082 5044,.op .sub 5085 6068 5232,.const 5093 1,.op .mul 5087 5070 5008,.op .add 5087 5087 5071,.op .add 5087 5087 5037,.op .sub 5090 5008 5232,.op .mul 5088 5070 5008,.op .add 5088 5088 5071,.op .add 5088 5088 5035,.op .sub 5091 5008 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5012,.op .sub 5092 5015 5232,.const 5100 1,.op .mul 5094 5070 6072,.op .add 5094 5094 5071,.op .add 5094 5094 5039,.op .sub 5097 6072 5232,.op .mul 5095 5070 6072,.op .add 5095 5095 5071,.op .add 5095 5095 5040,.op .sub 5098 6072 5232,.op .mul 5096 5070 5015,.op .add 5096 5096 5071,.op .add 5096 5096 5020,.op .sub 5099 5015 5232,.op .xor 5110 5012 3015,.op .xor 5111 5020 3015,.op .xor 5112 5046 3015,.op .xor 5113 5015 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z8:Op := .block [.const 5086 1,.op .mul 5080 5070 5008,.op .add 5080 5080 5071,.op .add 5080 5080 5036,.op .sub 5083 5008 5232,.op .mul 5081 5070 5008,.op .add 5081 5081 5071,.op .add 5081 5081 5038,.op .sub 5084 5008 5232,.op .mul 5082 5070 5015,.op .add 5082 5082 5071,.op .add 5082 5082 5012,.op .sub 5085 5015 5232,.const 5093 1,.op .mul 5087 5070 6072,.op .add 5087 5087 5071,.op .add 5087 5087 5041,.op .sub 5090 6072 5232,.op .mul 5088 5070 6072,.op .add 5088 5088 5071,.op .add 5088 5088 5042,.op .sub 5091 6072 5232,.op .mul 5089 5070 5015,.op .add 5089 5089 5071,.op .add 5089 5089 5020,.op .sub 5092 5015 5232,.const 5100 0,.op .xor 5110 5012 3015,.op .xor 5111 5020 3015,.op .xor 5112 5043 3015,.op .xor 5113 5015 3015,.op .xor 5114 5015 3015,.op .xor 5115 6068 3015]
def z9:Op := .seq (.block [.op .eq 5003 5013 5205]) (.branch 5003 z7 z8)
def z10:Op := .seq (.block [.op .eq 5003 5013 5204]) (.branch 5003 z6 z9)
def z11:Op := .seq (.block [.op .eq 5003 5013 5203]) (.branch 5003 z5 z10)
def z12:Op := .seq (.block [.op .eq 5003 5013 5202]) (.branch 5003 z4 z11)
def z13:Op := .seq (.block [.op .eq 5003 5013 5201]) (.branch 5003 z3 z12)
def z14:Op := .seq (.seq (.load 6069 5080) (.load 5031 5081)) (.seq (.block [.op .xor 6069 6069 5031]) (.seq (.store 5082 6069) (.block [.op .add 5080 5080 3006,.op .add 5081 5081 3006,.op .add 5082 5082 3006])))
def z15:Op := .seq (.seq (.seq (.seq (.seq (z14) (z14)) (.seq (z14) (z14))) (.seq (.seq (z14) (z14)) (.seq (z14) (z14)))) (.seq (.seq (.seq (z14) (z14)) (.seq (z14) (z14))) (.seq (.seq (z14) (z14)) (.seq (z14) (z14))))) (.seq (.seq (.seq (.seq (z14) (z14)) (.seq (z14) (z14))) (.seq (.seq (z14) (z14)) (.seq (z14) (z14)))) (.seq (.seq (.seq (z14) (z14)) (.seq (z14) (z14))) (.seq (.seq (z14) (z14)) (.seq (z14) (.seq (z14) (.block [.op .add 5080 5080 5083,.op .add 5081 5081 5084,.op .add 5082 5082 5085]))))))
def z16:Op := .repeatK 201 5264 64 z15
def z17:Op := .seq (.seq (.load 6069 5087) (.load 5031 5088)) (.seq (.block [.op .xor 6069 6069 5031]) (.seq (.store 5089 6069) (.block [.op .add 5087 5087 3006,.op .add 5088 5088 3006,.op .add 5089 5089 3006])))
def z18:Op := .seq (.seq (.seq (.seq (.seq (z17) (z17)) (.seq (z17) (z17))) (.seq (.seq (z17) (z17)) (.seq (z17) (z17)))) (.seq (.seq (.seq (z17) (z17)) (.seq (z17) (z17))) (.seq (.seq (z17) (z17)) (.seq (z17) (z17))))) (.seq (.seq (.seq (.seq (z17) (z17)) (.seq (z17) (z17))) (.seq (.seq (z17) (z17)) (.seq (z17) (z17)))) (.seq (.seq (.seq (z17) (z17)) (.seq (z17) (z17))) (.seq (.seq (z17) (z17)) (.seq (z17) (.seq (z17) (.block [.op .add 5087 5087 5090,.op .add 5088 5088 5091,.op .add 5089 5089 5092]))))))
def z19:Op := .repeatK 201 5264 64 z18
def z20:Op := .seq (.seq (.load 6069 5094) (.load 5031 5095)) (.seq (.block [.op .xor 6069 6069 5031]) (.seq (.store 5096 6069) (.block [.op .add 5094 5094 3006,.op .add 5095 5095 3006,.op .add 5096 5096 3006])))
def z21:Op := .seq (.seq (.seq (.seq (.seq (z20) (z20)) (.seq (z20) (z20))) (.seq (.seq (z20) (z20)) (.seq (z20) (z20)))) (.seq (.seq (.seq (z20) (z20)) (.seq (z20) (z20))) (.seq (.seq (z20) (z20)) (.seq (z20) (z20))))) (.seq (.seq (.seq (.seq (z20) (z20)) (.seq (z20) (z20))) (.seq (.seq (z20) (z20)) (.seq (z20) (z20)))) (.seq (.seq (.seq (z20) (z20)) (.seq (z20) (z20))) (.seq (.seq (z20) (z20)) (.seq (z20) (.seq (z20) (.block [.op .add 5094 5094 5097,.op .add 5095 5095 5098,.op .add 5096 5096 5099]))))))
def z22:Op := .repeatK 201 5264 64 z21
def z23:Op := .block [.const 5071 0,.op .add 5070 5070 5264]
def z24:Op := .seq (.seq (.block [.op .add 5004 5000 5207,.op .add 5004 5004 3006,.op .add 5013 5013 3006]) (.seq (.store 5004 5013) (.block [.op .add 5004 5004 3006]))) (.seq (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006])) (.seq (.store 5004 3015) (.block [.op .add 5000 5000 5212])))
def z25:Op := .seq (.seq (.seq (.seq (.block [.op .eq 5003 5013 5206]) (.seq (.branch 5003 z1 z24) (.block [.op .xor 5004 5000 3015]))) (.seq (.store 5004 5110) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5111)))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.store 5004 5112) (.block [.op .add 5004 5004 3006]))) (.seq (.store 5004 5113) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5114))))) (.seq (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.store 5004 5115) (.block [.op .add 5004 5004 3006]))) (.seq (.store 5004 5014) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5021)))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006]))) (.seq (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006])) (.seq (.store 5004 3015) (.block [.op .add 5004 5004 3006])))))
def z26:Op := .seq (.seq (.block [.op .add 5004 5000 5209]) (.store 5004 5070)) (.seq (.block [.op .add 5004 5004 3006]) (.store 5004 5071))
def z27:Op := .seq (.seq (.seq (.block [.op .shr 5014 5011 3006,.op .shr 5015 5014 3006,.op .mul 5016 5015 5014,.op .add 5020 5012 5016,.op .add 5021 5020 5016,.op .xor 5035 5005 3015,.op .add 5036 5005 5015,.op .mul 5016 5008 5014,.op .add 5037 5005 5016,.op .add 5038 5037 5015,.op .xor 5039 5006 3015,.op .add 5040 5006 5015,.op .mul 5016 6072 5014,.op .add 5041 5006 5016,.op .add 5042 5041 5015,.op .xor 5043 5007 3015,.op .add 5044 5007 5015,.op .mul 5016 6068 5014,.op .add 6325 5007 5016,.op .add 5046 6325 5015,.op .eq 5003 5013 5200]) (.branch 5003 z2 z13)) (.seq (.branch 5086 z16 z1) (.branch 5093 z19 z1))) (.seq (.seq (.branch 5100 z22 z1) (.block [.op .add 5071 5071 5232,.op .eq 5003 5071 5015])) (.seq (.branch 5003 z23 z1) (.seq (.block [.op .eq 5003 5070 5014]) (.branch 5003 z25 z26))))
def z28:Op := .block [.op .xor 5074 5013 3015,.const 5073 0]
def z29:Op := .block [.op .sub 5074 5013 5205,.const 5073 16]
def z30:Op := .block [.op .xor 6 5005 3015,.op .add 7 5006 5073,.op .add 8 5007 5073,.op .xor 9 5008 3015,.op .xor 10 6072 3015,.op .xor 11 6068 3015,.const 23 12]
def z31:Op := .block [.const 23 13]
def z32:Op := .block [.const 23 7,.const 5075 1]
def z33:Op := .block [.const 5075 0]
def z34:Op := .seq (.block [.op .eq 5003 5013 5202]) (.branch 5003 z32 z33)
def z35:Op := .block [.op .eq 5075 5013 5209]
def z36:Op := .block [.const 6012 0]
def z37:Op := .block [.op .sub 5000 5000 5212]
def z38:Op := .seq (.block [.op .eq 5003 5000 5001]) (.branch 5003 z36 z37)
def z39:Op := .seq (.block [.op .add 5013 5013 3006,.op .add 5004 5000 5208]) (.store 5004 5013)
def z40:Op := .seq (.seq (.seq (.block [.op .ltu 5003 5013 5205]) (.branch 5003 z28 z29)) (.seq (.block [.op .eq 24 5074 3015]) (.branch 24 z30 z31))) (.seq (.seq (.block [.op .eq 5003 5011 3015]) (.branch 5003 z34 z35)) (.seq (.worker) (.branch 5075 z38 z39)))
def dispatch:Op := .seq (.seq (.seq (.seq (.block [.op .eq 5003 6012 3006]) (.seq (.branch 5003 z0 z1) (.block [.op .xor 5004 5000 3015]))) (.seq (.load 5005 5004) (.seq (.block [.op .add 5004 5004 3006]) (.load 5006 5004)))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.seq (.load 5007 5004) (.block [.op .add 5004 5004 3006]))) (.seq (.seq (.load 5008 5004) (.block [.op .add 5004 5004 3006])) (.seq (.load 6072 5004) (.block [.op .add 5004 5004 3006]))))) (.seq (.seq (.seq (.load 6068 5004) (.seq (.block [.op .add 5004 5004 3006]) (.load 5011 5004))) (.seq (.block [.op .add 5004 5004 3006]) (.seq (.load 5012 5004) (.block [.op .add 5004 5004 3006])))) (.seq (.seq (.load 5013 5004) (.seq (.block [.op .add 5004 5004 3006]) (.load 5070 5004))) (.seq (.seq (.block [.op .add 5004 5004 3006]) (.load 5071 5004)) (.seq (.block [.op .add 5004 5004 3006,.op .ltu 5003 5264 5011]) (.branch 5003 z27 z40)))))
theorem certified:Fixed dispatch.ir 116577 0 29278:=by
  have hf:dispatch.fuel=116577:=by decide +kernel
  have hs:dispatch.size=29278:=by decide +kernel
  rw [← hf,← hs]
  exact Op.valid (by decide +kernel)
end Lvm6.Hybrid.Decoder.Walk.Dense.Strassen
end SourceHybridDecoderStrassen
section SourceSeparatePhase
namespace Lvm6.Hybrid.Decoder.Walk.Dense.Work
open RecursionFast Lvm.X Lvm6.X Quad.Tasks.Inner.Physical Strassen
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
noncomputable section
variable {M N P:Mem} {s:St} {p:Nat}
theorem word_xor_zero (a:Word):a ^^^ 0=a:=by simp
def phase:Op := .seq (.block [.op .ltu 5003 5013 5205]) (.branch 5003 z28 z29)
def initial:Op := .seq (.block [.op .eq 24 5074 3015]) (.branch 24 z30 z31)
def counts:Op := .seq (.block [.op .eq 5003 5011 3015]) (.branch 5003 z34 z35)
def finish:Op := .branch 5075 z38 z39
def prepare:Op := .seq phase initial
theorem z40_eq:z40 = .seq prepare (.seq counts (.seq .worker finish)):=rfl
def shift (p:Nat):=if p < 5 then 0 else 16
structure Phase (M N:Mem) (p:Nat):Prop where
  shiftReg:rd N 5073=toWord (shift p)
  stepReg:rd N 5074=toWord (p%5)
  keep : ∀ v,v≠5003→v≠5073→v≠5074→ rd N v=rd M v
theorem phase_ok (I:Array Word) (h:65536≤s.M.size)
    (h5:rd s.M 5205=5) (hz:rd s.M 3015=0)
    (hph:rd s.M 5013=toWord p) (hp:p < 10) :
    Phase s.M (semXIR I phase.ir s).M p:=by
  have hl:toWord p < 5↔p < 5:=by
    change (toWord p).toNat < 5↔_
    rw [toNat_toWord (Nat.lt_trans hp (by decide))]
  have hne:(1:Word)≠0:=by decide
  by_cases hs:p < 5
  · have he:p%5=p:=Nat.mod_eq_of_lt hs
    refine ⟨?_,?_,fun v hv h₁ h₂ => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega))
        only [phase,z28,z29,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
         rd_set_self,rd_set_ne,hph,hz,h5,hl,hs,shift,he,ite_eq_left,ite_eq_right,hne,word_xor_zero]
    rfl
  · have he:toWord (p%5)=toWord p - 5:=by
      have hh:p%5+5=p:=by lia
      exact (BitVec.add_sub_cancel (toWord (p%5)) (toWord 5)).symm.trans
        (by rw [toWord_add,hh];rfl)
    refine ⟨?_,?_,fun v hv h₁ h₂ => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega))
        only [phase,z28,z29,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
         rd_set_self,rd_set_ne,hph,hz,h5,hl,hs,shift,he,ite_eq_left,ite_eq_right,hne,word_xor_zero]
    rfl
def Boot (M N:Mem):=rd N 6=rd M 5005∧rd N 7=rd M 5006 + rd M 5073 ∧
    rd N 8=rd M 5007 + rd M 5073∧rd N 9=rd M 5008∧rd N 10=rd M 6072 ∧
    rd N 11=rd M 6068
structure Initial (M N:Mem) (p:Nat):Prop where
  trigger:rd N 24=(if p % 5=0 then 1 else 0)
  rows:rd N 23=(if p % 5=0 then 12 else 13)
  boot:p % 5=0→Boot M N
  keep : ∀ v,v≠23→v≠24→(v < 6∨11 < v∨p%5≠0)→ rd N v=rd M v
theorem initial_ok (I:Array Word) (h:65536≤s.M.size)
    (hz:rd s.M 3015=0) (hph:rd s.M 5074=toWord (p%5)) :
    Initial s.M (semXIR I initial.ir s).M p:=by
  have hl:toWord (p%5)=0↔p%5=0:=by
    constructor
    · intro he
      rw [← toNat_toWord (show p%5 < 2^64 by omega),he];rfl
    · intro he;rw [he];rfl
  have hne:(1:Word)≠0:=by decide
  by_cases hs:p%5=0
  · refine ⟨?_,?_,fun _ => ?_,fun v hv h₁ h₂ => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega))
        only [Boot,initial,z30,z31,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
         rd_set_self,rd_set_ne,hph,hz,hl,ite_eq_left hs,ite_eq_right hne,word_xor_zero,and_self]
  · refine ⟨?_,?_,fun h' => (hs h').elim,fun v hv h₁ h₂ => ?_⟩ <;>
      simp (disch:=first | decide | ((try simp only [size_set]);first | (apply Nat.lt_of_lt_of_le (m:=2^34);decide;assumption) | omega))
        only [initial,z30,z31,Op.ir,semXIR,runPrims_cons,runPrims_nil,Prim.run,XOp.eval,
         rd_set_self,rd_set_ne,hph,hz,hl,ite_eq_right hs,ite_true]
end
end Lvm6.Hybrid.Decoder.Walk.Dense.Work
end SourceSeparatePhase
